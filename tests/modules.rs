use clockwing_lang::{
    analyze, check_definitions, compile, contract::examine, evaluate, failing_test, format_source,
    inspect, project::Project, simulate, test_program, trace_calls, wasm, Profile,
};

const HOST: &str = include_str!("../profiles/local.host");
const PEAK: &str = include_str!("../projects/features/peak.cw");
const TRAVEL: &str = include_str!("../projects/features/travel.cw");
const MAIN: &str = include_str!("../projects/features/main.cw");
const A: &str = "module A {
    fn hidden(x: bool) -> bool { return !x; }
    export fn f(x: bool) -> bool { return hidden(x); }
}";
const B: &str = "module B {
    import A.f as invert;
    fn hidden(x: bool) -> bool { return invert(x); }
    export fn f(x: bool) -> bool { return !hidden(x); }
}";

fn example() -> Project {
    Project::load(
        include_str!("../projects/features/app.cwp").to_owned(),
        |file| {
            Ok(match file {
                "peak.cw" => PEAK,
                "travel.cw" => TRAVEL,
                "main.cw" => MAIN,
                _ => panic!("unexpected source"),
            }
            .to_owned())
        },
    )
    .unwrap()
}

fn run(src: &str, calls: &[&str]) -> String {
    evaluate(
        src,
        &calls.iter().map(|x| x.to_string()).collect::<Vec<_>>(),
    )
    .unwrap()
}

#[test]
fn one_interface_per_spelling_and_no_implicit_reexport() {
    let source = format!("{A} {B} import A.f; import B.f as keep;");
    assert_eq!(
        run(
            &source,
            &["A.f(false)", "B.f(false)", "keep(false)", "f(false)"]
        ),
        "true\nfalse\nfalse\ntrue"
    );
    let display = inspect(&source, false).unwrap();
    assert!(display.contains("A.f(") && display.contains("B.f("));
    assert!(!display.contains("hidden") && !display.contains("invert"));
    assert!(check_definitions(&source).unwrap().contains("B.hidden"));
    for key in [
        "A.hidden", "B.hidden", "B.invert", "invert", "hidden", "C.f", "A.A.f",
    ] {
        let call = format!("{key}(false)");
        assert!(
            evaluate(&source, std::slice::from_ref(&call)).is_err(),
            "{key}"
        );
        assert!(trace_calls(&source, std::slice::from_ref(&call), true).is_err());
        assert!(test_program(&source, &format!("test access {{ accept {call}; }}")).is_err());
        assert!(examine(&source, key, 2).is_err());
    }
    assert_eq!(examine(&source, "keep", 2), examine(&source, "B.f", 2));
    examine(&source, "f", 2).unwrap();
    let renamed = source.replace("import B.f as keep;", "import B.invert as keep;");
    assert!(check_definitions(&renamed).is_err());
}

#[test]
fn private_implementations_can_share_names_but_cannot_poison_other_scopes() {
    let p = example();
    let src = p.source();
    test_program(src, include_str!("../projects/features/features.cwt")).unwrap();
    let report = check_definitions(src).unwrap();
    assert!(report.contains("Travel.normalize") && report.contains("Peak.normalize"));
    let signatures = p.inspect(false).unwrap();
    assert!(signatures.contains("peak.cw:6") && signatures.contains("travel.cw:6"));
    assert!(!signatures.contains("normalize"));
    assert!(signatures.contains("Imported as peak[2]"));
    assert!(signatures.contains("Imported as travel[4]"));
    let trace = p
        .trace_calls(&["summarize[3]([3,-2,4])".into()], true)
        .unwrap();
    assert!(
        trace.contains("Peak.normalize") && trace.contains("Travel.normalize"),
        "{trace}"
    );
    for name in [
        "Peak.measure",
        "travel[5]",
        "travel[1]",
        "measure[2]",
        "Travel.normalize",
    ] {
        let call = format!("{name}([1, 2])");
        assert!(evaluate(src, &[call]).is_err());
    }
    let bound = src.replace(
        "import Travel.measure as travel;",
        "import Travel.measure as peak;",
    );
    let message = p.locate(check_definitions(&bound).unwrap_err());
    assert!(
        message.contains("main.cw:2") && message.contains("conflicting import"),
        "{message}"
    );
}

#[test]
fn module_functions_charge_every_use_and_respect_the_exact_deadline() {
    let p = example();
    let host = Profile::parse(HOST).unwrap();
    for (n, ops, response) in [(2, 55, 140), (3, 83, 196), (4, 111, 252)] {
        let s = p
            .source()
            .replace("entry summarize[3]", &format!("entry summarize[{n}]"));
        let program = compile(&s).unwrap();
        assert_eq!(program.code.len(), ops);
        assert_eq!(analyze(&program, &host).response, response);
        assert_eq!(program.bind(&host).is_ok(), n < 4);
        let exact = s.replace("200us", &format!("{response}us"));
        let before = s.replace("200us", &format!("{}us", response - 1));
        compile(&exact).unwrap().bind(&host).unwrap();
        assert!(compile(&before).unwrap().bind(&host).is_err());
    }
}

#[test]
fn no_hidden_dispatch_or_storage_in_deployed_code() {
    let host = Profile::parse(HOST).unwrap();
    let flat = "fn flip(x: bool) -> bool { return !x; }
        fn go(x: bool) -> bool { return flip(x); }";
    let named = format!("{A} import A.f as go;");
    let guest = |src: &str| {
        let code = format!("{src} entry go sporadic 5ms deadline 500us fallback false;");
        let p = compile(&code).unwrap();
        wasm(&p, &host).unwrap()
    };
    assert_eq!(guest(flat), guest(&named));
    let entry = format!(
        "{PEAK} import Peak.measure as sample;
      entry sample[2] every 2ms deadline 200us fallback 0;"
    );
    let compiled = compile(&entry).unwrap();
    assert_eq!(compiled.name, "Peak.measure[2]");
    let calls = "sample[2]([-3,4])\nPeak.measure[2]([-4, 2])";
    assert_eq!(
        simulate(&entry, &host, calls)
            .unwrap()
            .summary
            .lines()
            .count(),
        2
    );
}

#[test]
fn identical_aliases_share_external_state_and_step_instances_are_independent() {
    let s = "module Delay {
        export fn last(x:u8) -> u8 ensures {result == old} ensures {after(old) == x} {
            state old:u8 = 0;
            let y=old;
            old=x;
            return y;
        }
    }
    import Delay.last;
    import Delay.last as prior;
    fn pair(x:u8,y:u8) -> [u8;2] {
        let l=step last(x);
        let r=step prior(y);
        return [l,r];
    }
    entry pair every 2ms deadline 200us fallback [0;2];";
    let suite = "test histories {
      expect last(6) == 0;
      expect prior(7) == 6;
      expect pair(4,5) == [0,0];
      expect Delay.last(9) == 7;
      expect pair(6,7) == [4,5];
      expect last(2) == 9;
      expect pair(2,3) == [6,7];
    }";
    test_program(s, suite).unwrap();
    let fmt = format_source(s).unwrap();
    test_program(&fmt, suite).unwrap();
    assert_eq!(format_source(&fmt).unwrap(), fmt);
}

#[test]
fn shared_data_and_local_variables_are_not_call_aliases() {
    let s = "const Top=8;
      type Byte=int[0..=8];
      struct Item { amount:Byte }
      module Value {
        export fn amount(p: Item) -> Byte {return Top - p.amount;}
      }
      import Value.amount;
      fn extract(amount:Item)->Byte {return amount(amount);}";
    assert_eq!(run(s, &["extract(Item {amount:2})"]), "6");
    let contextual = "fn module(import: u8) -> u8 {let export=import;return export;}
      fn as(x:u8)->u8 {return module(x);}";
    assert_eq!(run(contextual, &["as(45)"]), "45");
    assert_eq!(run(&format_source(contextual).unwrap(), &["as(45)"]), "45");
}

#[test]
fn malformed_or_ambiguous_names_fail_closed() {
    for s in [
        format!("{A} {A}"),
        format!("{B} {A}"),
        format!("{A} import A.hidden;"),
        format!("{A} import A.missing;"),
        format!("{A} import A.f; import A.f;"),
        format!("{A} import A.f as f; fn f(x:u8)->u8 {{return x;}}"),
        format!("{A} fn g(x:bool)->bool {{return f(x);}} import A.f;"),
        format!("{A} fn g(x:bool)->bool {{return A.f(x);}}"),
        format!("{A} import A.f; {B}"),
        format!("fn f(x:u8)->u8 {{return x;}} {A}"),
        format!("type f=u8; {A}"),
        format!("{A} const c=1; import A.f as c;"),
        format!("{A} import A.f as true;"),
        format!("{A} entry f deadline 300us fallback false;"),
        format!("{A} entry A.f deadline 300us fallback false;"),
        "module Bad { fn hidden(x:u8)->u8 {return x;} }".into(),
        "module Bad { export fn recursive(x:u8)->u8 {return recursive(x);} }".into(),
        "module Bad { import Bad.f; export fn f(x:u8)->u8 {return x;} }".into(),
        "module Bad { export fn f(x:u8)->u8 {return x;} fn f(x:u8)->u8 {return x;} }".into(),
        "module Bad { export fn f[f in 1..=2](x:u8)->u8 {return x;} }".into(),
        "module Bad { export fn f(x:u8)->u8 {return x;} import Bad.f as y; }".into(),
        "module Bad { export fn f(x:u8)->u8 {return x;} module B {} }".into(),
        "export fn f(x:bool)->bool {return x;}".into(),
        format!("{A} module Empty {{import A.f;}}"),
        format!("{A} module E {{import A.f; export fn f(x:bool)->bool {{return x;}}}}"),
    ] {
        assert!(check_definitions(&s).is_err(), "accepted {s}");
    }
}

#[test]
fn module_limits_and_identifier_lengths_are_enforced() {
    let many = |n| {
        (0..n)
            .map(|i| format!("module M{i} {{export fn f(x:bool)->bool {{return x;}}}}\n"))
            .collect::<String>()
    };
    check_definitions(&many(16)).unwrap();
    assert!(check_definitions(&many(17)).is_err());
    let function = |n| {
        format!(
            "module {} {{export fn {}[N in 1..=1](x:bool)->bool {{return x;}}}}",
            "A".repeat(n),
            "b".repeat(n)
        )
    };
    let call = format!("{}.{}[1](true)", "A".repeat(48), "b".repeat(48));
    assert_eq!(run(&function(48), &[&call]), "true");
    assert!(check_definitions(&function(49)).is_err());
    let imports = |n| {
        format!(
            "{A} module B {{ {} export fn g(x:bool)->bool {{return x;}} }}",
            (0..n)
                .map(|i| format!("import A.f as g{i};"))
                .collect::<String>()
        )
    };
    check_definitions(&imports(127)).unwrap();
    assert!(check_definitions(&imports(128)).is_err());
}

#[test]
fn counterexamples_identify_the_export_and_do_not_leak_private_calls() {
    let src = "module M {
        fn hidden(x:bool)->bool ensures {result == x} {return !x;}
        export fn visible(x:bool)->bool {return hidden(x);}
    } import M.visible as expose;";
    let alias = "test fault {accept expose(true);}";
    let canonical = "test fault {accept M.visible(true);}";
    let name = failing_test(src, alias).unwrap();
    assert_eq!(name.name, "M.visible");
    assert_eq!(name.slot, failing_test(src, canonical).unwrap().slot);
    assert!(failing_test(src, "test no {accept M.hidden(true);}").is_err());
    assert!(examine(src, "expose", 2).is_err());
}
