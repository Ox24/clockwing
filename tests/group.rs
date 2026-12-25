use clockwing_lang::contract::{Group, LibrarySource};
use clockwing_lang::{compile, project::Project, wasm, Profile};

const HELPER: &str = "fn wide(x: u8) -> u16 { return 2 * x; }";
const A: &str = "fn a(x:u8)->u16 { return wide(x); } entry a every 1ms deadline 100us fallback 0;";
const B: &str =
    "fn b(x:u8)->u16 { return wide(x)+1; } entry b sporadic 5ms deadline 250us fallback 0;";
const WIRE: &str = include_str!("../projects/wire/wire.cw");

fn group<'a>(texts: &[&'a str], fresh: bool) -> Group<'a> {
    let docs = texts
        .iter()
        .map(|s| LibrarySource::Text(s))
        .collect::<Vec<_>>();
    Group::new(&docs, fresh).unwrap()
}

#[test]
fn two_files_share_a_private_definition_and_each_concrete_size() {
    let load = |manifest: &str| {
        Project::load(manifest.to_owned(), |name| {
            Ok(match name {
                "wire.cw" => WIRE,
                "pixel.cw" => include_str!("../projects/wire/pixel.cw"),
                "elapsed.cw" => include_str!("../projects/wire/elapsed.cw"),
                _ => panic!(),
            }
            .to_owned())
        })
        .unwrap()
    };
    let a = load(include_str!("../projects/wire/pixel.cwp"));
    let b = load(include_str!("../projects/wire/elapsed.cwp"));
    let inputs = [LibrarySource::Project(&a), LibrarySource::Project(&b)];
    let plan = Group::new(&inputs, false).unwrap();
    assert_eq!((plan.size(), plan.total(), plan.reused()), (2, 10, 4));
    assert_eq!(plan.donor(0), None);
    assert_eq!(plan.donor(1), Some(0));
    let text = plan.plan();
    assert!(text.contains("2\t3\tWire.words[3]\t43\t0\treuse\t1\t126\t4\n"));
    assert!(text.contains("2\t4\telapsed\t38\t0\tentry\t0\t0\t0\n"));
    assert!(text.contains("1\t4\tpixel\t52\t0\tentry\t0\t0\t0\n"));
    assert_eq!(group(&[a.source(), b.source()], false).plan(), text);
    let no = Group::new(&inputs, true).unwrap();
    assert_eq!((no.total(), no.reused(), no.is_fresh()), (10, 0, true));
    assert_eq!(no.plan().matches("\tentry\t").count(), 2);
    assert!(no.plan().starts_with(&format!(
        "clockwing-plan\t1\t{}\tfresh\t2\n",
        env!("CARGO_PKG_VERSION")
    )));
}

#[test]
fn use_tokens_through_the_last_complete_top_level_definition() {
    let first = format!("{HELPER} {A}");
    let other = format!(
        "// reader A\r\n {} \r\n{B}",
        HELPER.replace("2 * x", "2*x // same arithmetic\n")
    );
    let plan = group(&[&first, &other], false);
    assert_eq!(plan.reused(), 1);
    let lib="module L { fn private(x:u8)->u8 {return x;} export fn public(x:u8)->u8 {return private(x);} }";
    assert_eq!(
        group(&[lib, &lib.replace("public(", "visible(")], false).reused(),
        0
    );
    let one = format!("{HELPER} fn tail(x:u8)->u16 {{ return wide(x); }}");
    assert_eq!(
        group(
            &[&one, &one.replace("return wide(x);", "return wide(x)+1;")],
            false
        )
        .reused(),
        1
    );
    assert_eq!(
        group(
            &[&one, &one.replace("u16 { return 2", "i16 { return 2")],
            false
        )
        .reused(),
        0
    );
}

#[test]
fn changing_an_earlier_assumption_prevents_transport_even_for_equal_binaries() {
    let body = format!("const C = 2; {HELPER} {A}");
    let other = body.replace("C = 2", "C = 3");
    let profile = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    let guest = |s: &str| wasm(&compile(s).unwrap(), &profile).unwrap();
    assert_eq!(guest(&body), guest(&other));
    assert_eq!(group(&[&body, &other], false).reused(), 0);
    for changed in [
        HELPER.replace("{ return", "budget 7 ops { return"),
        HELPER.replace("{ return", "ensures { result <= 510 } { return"),
        HELPER.replace("2 * x", "x * 2"),
        HELPER.replace("fn wide", "shared fn wide"),
        HELPER.replace("wide(", "other("),
        HELPER.replace("u8", "int[0..=254]"),
    ] {
        assert_eq!(group(&[HELPER, &changed], false).reused(), 0, "{changed}");
    }
}

#[test]
fn prefer_most_matches_then_earliest_and_never_reuse_an_entry() {
    let lib = format!("{HELPER} fn post(x:u8)->u16 {{ return wide(x); }}");
    let first = format!("{lib} {A}");
    let later = format!("{lib} {B}");
    let plan = group(&[HELPER, &first, &later, &first], false);
    assert_eq!((plan.total(), plan.reused()), (10, 5));
    assert_eq!(
        (plan.donor(1), plan.donor(2), plan.donor(3)),
        (Some(0), Some(1), Some(1))
    );
    assert_eq!(plan.plan().matches("\tentry\t").count(), 3);
    let as_entry = format!("{HELPER} entry wide deadline 100us fallback 0;");
    assert_eq!(group(&[HELPER, &as_entry], false).reused(), 0);
    assert_eq!(group(&[&as_entry, HELPER], false).reused(), 0);
    assert_eq!(group(&[&as_entry, &as_entry], false).reused(), 0);
}

#[test]
fn malformed_sources_and_empty_groups_never_yield_a_plan() {
    for k in [0, 1, 9] {
        assert!(Group::new(&vec![LibrarySource::Text(HELPER); k], false).is_err());
    }
    assert!(Group::new(&[LibrarySource::Text(HELPER); 8], false).is_ok());
    let bad = Group::new(
        &[LibrarySource::Text(HELPER), LibrarySource::Text("x")],
        false,
    );
    assert!(bad.err().unwrap().contains("document 2"));
}

#[test]
fn shared_lemma_uses_no_second_symbolic_check_or_seed_search() {
    let second = format!("{HELPER} {B}");
    for fresh in [true, false] {
        let set = group(&[HELPER, &second], fresh);
        let mut queries = 0;
        let mut checked = vec![];
        let proof = set
            .proof(
                |query| {
                    queries += 1;
                    // Each function has one u8 argument and admits zero.
                    Ok(if query.contains("(get-value ") {
                        "sat\n((v0 0))"
                    } else {
                        "sat"
                    }
                    .to_owned())
                },
                |doc, p| {
                    checked.push((doc, p.name.clone()));
                    Ok(())
                },
            )
            .unwrap();
        assert_eq!(queries, 2 * (set.total() - set.reused()));
        assert_eq!(checked.len(), if fresh { 3 } else { 2 });
        assert_eq!(
            proof
                .matches("theorem first : seeded old Scan.program")
                .count(),
            checked.len()
        );
        assert_eq!(proof.contains("ClockwingReuse.transfer (k := 0)"), !fresh);
        assert!(proof.contains("namespace GroupProof.Document2"));
        assert!(!proof.contains("sorryAx"));
    }
}
