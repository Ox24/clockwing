use clockwing_lang::system::{Manifest, Slot, Supply, System};
use clockwing_lang::{compile, Profile};
const HEADER: &str = include_str!("../systems/control.cws");
const HOST: &str = include_str!("../profiles/local.host");
const THERMAL: &str = include_str!("../examples/thermal.cw");

fn assemble(raw: &str, a: u32, b: u32) -> Result<System, String> {
    System::build(Manifest::parse(raw.to_string())?, |label| {
        Ok(match label {
            "../examples/thermal.cw" => THERMAL.to_string(),
            "../blocks/pair.cw" => include_str!("../blocks/pair.cw").to_string(),
            "../blocks/merge.cw" => include_str!("../blocks/merge.cw").to_string(),
            "../profiles/local.host" => HOST.to_string(),
            "arbiter.host" => HOST.replace("phase 0", &format!("phase {a}")),
            "inputs.host" => HOST.replace("phase 0", &format!("phase {b}")),
            _ => return Err(format!("unknown file {label}")),
        })
    })
}

#[test]
fn response_time_inverts_the_supply_bound_without_rounding_down() {
    for width in 1..=35 {
        for loss in 0..width {
            let model = Supply::new(width, loss).unwrap();
            let mut work = 0;
            for n in 0..=4 * width {
                if n > 0 && (n - 1) % width >= loss {
                    work += 1
                }
                assert_eq!(model.minimum(n.into()), work);
                let d = model.latency(work) as u64;
                assert!(d <= n.into());
                assert_eq!(model.minimum(d), work);
                if d > 0 {
                    assert!(model.minimum(d - 1) < work)
                }
            }
        }
    }
    let extreme = Supply::new(u32::MAX, u32::MAX - 1).unwrap();
    assert_eq!(
        extreme.latency(u64::MAX),
        u128::from(u64::MAX) * u128::from(u32::MAX)
    );
    let full = Supply::new(u32::MAX, 0).unwrap();
    assert_eq!(full.minimum(u64::MAX), u64::MAX);
}

#[test]
fn every_short_availability_word_including_partial_windows() {
    // Bits denote unavailable quanta. Appending service at either end
    // preserves legal words, so the partial prefixes are realizable too.
    let length = 12u32;
    for width in 1..=6u32 {
        let mask = (1u32 << width) - 1;
        for loss in 0..width {
            let supply = Supply::new(width, loss).unwrap();
            let mut low = [u64::MAX; 13];
            for bits in 0..(1u32 << length) {
                if (0..=length - width).any(|s| ((bits >> s) & mask).count_ones() > loss) {
                    continue;
                }
                for n in 0..=length {
                    let idle = (bits & ((1u32 << n) - 1)).count_ones();
                    let done = u64::from(n - idle);
                    assert!(done >= supply.minimum(n.into()));
                    low[n as usize] = low[n as usize].min(done);
                }
            }
            for n in 0..=length {
                assert_eq!(low[n as usize], supply.minimum(n.into()))
            }
        }
    }
    let aligned = 0b0001_1000_u8;
    assert_eq!((aligned & 15).count_ones(), 1);
    assert_eq!((aligned >> 4).count_ones(), 1);
    assert_eq!(((aligned >> 2) & 15).count_ones(), 2);
}

#[test]
fn shared_processor_checks_all_three_constraints() {
    let system = assemble(HEADER, 40, 80).unwrap();
    assert_eq!(
        system
            .jobs
            .iter()
            .map(|j| j.limits.slot.length)
            .collect::<Vec<_>>(),
        [32252, 32924, 33732]
    );
    assert!(system
        .report()
        .contains("Minimum separation from task 1: 7076 ns"));
    assert!(assemble(HEADER, 40, 72).unwrap_err().contains("-924 ns"));
    assert!(assemble(HEADER, 40, 73).is_ok());
    assert!(assemble(HEADER, 33, 999).is_err()); // wrap into next period
    let bad = HEADER.replace("exit 1500", "exit 4533");
    let err = assemble(&bad, 40, 80).unwrap_err();
    assert!(
        err.contains("publication needs 8001 ns") && err.contains("deficit 1 ns"),
        "{err}"
    );
    // Pair is the limiting task. No other change is needed at equality.
    assert!(assemble(&HEADER.replace("exit 1500", "exit 4532"), 40, 80).is_ok());
    assert!(
        assemble(&HEADER.replace("entry 6000", "entry 23529"), 40, 80)
            .unwrap_err()
            .contains("preparation needs")
    );
    assert!(
        assemble(&HEADER.replace("memory 196608", "memory 196607"), 40, 80)
            .unwrap_err()
            .contains("196608")
    );
}

#[test]
fn time_and_costs_do_not_wrap_around() {
    let t = Manifest::parse(HEADER.replace("opcode 4", "opcode 4294967295"))
        .unwrap()
        .target;
    let err = t
        .account(&compile(THERMAL).unwrap(), &Profile::parse(HOST).unwrap())
        .unwrap_err();
    assert!(err.contains("preparation needs"), "{err}");
    let long = Slot {
        period: 4_294_967_295_000,
        phase: 0,
        length: 1000,
    };
    let late = Slot {
        phase: long.period - 1000,
        ..long
    };
    assert_eq!(long.gap(late), Ok(0));
    assert_eq!(late.gap(long), Ok(0));
    assert_eq!(
        long.gap(Slot {
            phase: late.phase + 1,
            ..late
        }),
        Ok(-1)
    );
    assert!(long.gap(Slot { period: 0, ..long }).is_err());
}

#[test]
fn unrelated_periods_can_conflict_long_after_the_first_release() {
    let a = Slot {
        period: 19_000,
        phase: 0,
        length: 1000,
    };
    let b = Slot {
        period: 17_000,
        phase: 2000,
        length: 1000,
    };
    assert!(a.phase + a.length <= b.phase);
    assert_eq!(a.gap(b), Ok(-1000));
    let b = Slot {
        period: 17_000,
        phase: 6_000,
        length: 1000,
    };
    assert_eq!(a.gap(b), Ok(-1000));
    assert_eq!(3 * a.period, b.phase + 3 * b.period);
}

#[test]
fn bad_manifests_are_rejected_before_loading_tasks() {
    for raw in [
        HEADER.replace("supply 5000", "supply 1000"),
        HEADER.replace("opcode 4", "opcode 0"),
        HEADER.replace("exit 1500", "exit -1"),
        HEADER.replace("entry", "enter"),
        HEADER.replace("run ", "spawn "),
        HEADER.replace("inputs.host", "/inputs.host"),
        HEADER.replace("inputs.host", "a:c.host"),
        HEADER.replace("inputs.host", "inputs.cw"),
        HEADER.replace("inputs.host", "a//inputs.host"),
        HEADER.replace("memory 196608", "memory 9999999999999"),
        HEADER.split("run ").next().unwrap().into(),
        format!("{HEADER}{}", "run a.cw b.host\n".repeat(6)),
        format!("{HEADER}#{}", "z".repeat(16384)),
    ] {
        assert!(Manifest::parse(raw).is_err())
    }
}

#[test]
fn proof_binds_manifest_program_and_module_bytes() {
    let source = format!("# quote: #eval unsafeCode\n{HEADER}");
    let s = assemble(&source, 40, 80).unwrap();
    let cert = s.certificate().unwrap();
    assert!(!cert.contains("unsafeCode"));
    assert!(cert.contains("theorem deadlines : Verified manifest entries"));
    assert_eq!(cert.matches("theorem from_source : Delivered").count(), 3);
    assert_eq!(cert.matches("def published : List Nat :=").count(), 3);
    assert!(!cert.contains("sorry"));
    assert!(!cert.contains("native_decide"));
}
