use clockwing_lang::{
    bus, compile,
    core::{io::Wire, process::*, Image, Machine, Stamp},
    Profile,
};

const CW: &str = include_str!("../examples/diverter.cw");
const HOST: &str = include_str!("../profiles/pac.host");
const CAP: &str = include_str!("../traces/diverter.bus");

fn replay(s: &str) -> Result<String, String> {
    bus(&compile(CW).unwrap(), &Profile::parse(HOST).unwrap(), s)
}

#[test]
fn generation_and_physical_age() {
    let packet = Packet {
        session: 7,
        sequence: 9,
        sampled_us: 1000,
        bytes: &[1],
        healthy: true,
    };
    let expected = Expected {
        session: 7,
        sequence: 9,
        nominal_us: 1000,
        read_us: 1100,
        skew_us: 15,
    };
    let frame = receive(Some(packet), expected).unwrap();
    assert_eq!(frame.age, 115);
    for actual in 985..=1015 {
        assert!(1100 - actual <= frame.age);
    }
    let fail = |p, e| receive(p, e).unwrap_err();
    assert_eq!(fail(None, expected), LinkFault::Missing);
    assert_eq!(
        fail(
            Some(Packet {
                healthy: false,
                ..packet
            }),
            expected
        ),
        LinkFault::Health
    );
    assert_eq!(
        fail(
            Some(packet),
            Expected {
                session: 8,
                ..expected
            }
        ),
        LinkFault::Session
    );
    assert_eq!(
        fail(
            Some(packet),
            Expected {
                sequence: 10,
                ..expected
            }
        ),
        LinkFault::Sequence
    );
    assert_eq!(
        fail(
            Some(packet),
            Expected {
                nominal_us: 1001,
                ..expected
            }
        ),
        LinkFault::Timestamp
    );
    assert_eq!(
        fail(
            Some(packet),
            Expected {
                read_us: 984,
                ..expected
            }
        ),
        LinkFault::Future
    );
    assert_eq!(
        fail(
            Some(packet),
            Expected {
                read_us: u64::MAX,
                ..expected
            }
        ),
        LinkFault::Age
    );
    assert_eq!(
        receive(
            Some(Packet {
                sampled_us: u64::MAX,
                ..packet
            }),
            Expected {
                nominal_us: u64::MAX,
                read_us: u64::MAX,
                ..expected
            }
        )
        .unwrap()
        .age,
        15
    );
}

#[test]
fn packed_traffic_matches_hand_calculation() {
    let expected = "cycle fault detail age_us image
1 Ok - 240 89
2 Ok - 240 85
3 Sequence eye.Sequence - 89
4 Invalid axis.Missing - 89
5 Invalid eye.Health - 89
6 Invalid Restart - 89
7 Invalid eye.Session - 89
8 Invalid axis.Timestamp - 89
9 Invalid ShortFrame - 89
10 Late - 240 89
11 Ok - 240 89
12 Ok - 240 85
13 Ok - 240 89
";
    assert_eq!(replay(CAP).unwrap(), expected);
    assert!(replay(&CAP.replace("2/1960/0001", "2/1960/0011"))
        .unwrap()
        .contains("2 Ok - 240 89"));
    assert!(replay(&CAP.replace("scan 2 7  5", "scan 2 7 21"))
        .unwrap()
        .contains("2 Invalid Jitter"));
    let gap = CAP
        .lines()
        .filter(|l| !l.starts_with("scan 11 "))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(replay(&gap).unwrap().contains("12 Invalid Gap - 89"));
}

#[test]
fn bad_capture_and_mapping_are_diagnostics() {
    for s in [
        CAP.replace("eye 0 bit3", "missing 0 bit3"),
        CAP.replace("bit3", "bit2"),
        CAP.replace("domain 1", "domain 4097"),
        CAP.replace("domain 1", "domain 0"),
        CAP.replace("axis 1 bit4", "axis 1 i16"),
        CAP.replace("axis 1 bit0", "axis 4096 bit0"),
        CAP.replace("0 bit2", "1 bit2"),
        CAP.replace("0 bit2", "0 i32"),
        CAP.replace("7/1/1000/08", "7/1/1000/0x"),
        CAP.replace("7/1/1000/08", "7/1/1000/0"),
        CAP.replace("7/1/1000/08", "7/1/1000/08/00"),
        CAP.replace("7/1/1000/08", "7/1/1000/ä"),
        CAP.replace("scan 1 ", "scan 18446744073709551615 "),
        CAP.replace("scan 1 ", "scan 0 "),
        CAP.replace("48 81", "48 8100"),
        CAP.replace("read detected eye 0 bit3", ""),
        CAP.replace("write inhibit 0 bit3", ""),
        CAP.to_string() + "\nwrite inhibit 0 bit3",
    ] {
        assert!(replay(&s).is_err(), "{s}");
    }
}

#[test]
fn counter_rollover_requires_an_exact_timestamp() {
    let mut s = CAP.split("scan 1 ").next().unwrap().to_string();
    for cycle in u32::MAX as u64..=u32::MAX as u64 + 1 {
        let n = cycle as u32;
        let t = cycle * 1000;
        s.push_str(&format!(
            "scan {cycle} 7 5 48 81 7/{n}/{t}/08 7/{n}/{}/0001\n",
            t - 40
        ));
    }
    assert!(replay(&s).unwrap().contains("4294967296 Ok - 240 85"));
    let old = s.replace("7/0/4294967296000/08", "7/0/0/08");
    assert!(replay(&old).unwrap().contains("eye.Timestamp"));
}

#[test]
fn signed_words_and_untouched_bits() {
    let p = compile(
        "task Wiring period 1000 deadline 1000 fresh 1000
output high : bool at 0 fallback false
output val : int[-32768,32767] at 1 fallback -130
output big : int[-2147483648,2147483647] at 5 fallback 75000
write big = -2147483648
write val = -32768
write high = true",
    )
    .unwrap();
    let task = p.task(10);
    let mut vm = Machine::new(&task);
    let bindings = [
        Destination {
            logical: 1,
            offset: 1,
            wire: Wire::I16,
        },
        Destination {
            logical: 0,
            offset: 0,
            wire: Wire::Bit(3),
        },
        Destination {
            logical: 5,
            offset: 3,
            wire: Wire::I32,
        },
    ];
    let plan = OutputPlan::new(&task, 8, &bindings).unwrap();
    let base = [0x81; 8];
    let mut shadow = [0; 8];
    let result = vm.prepare(&task, &[0; 128], Stamp::default()).finish(20);
    plan.stage(result.output, &base, &mut shadow).unwrap();
    assert_eq!(shadow, [0x89, 0, 128, 0, 0, 0, 128, 0x81]);
    plan.stage(&task.fallback, &base, &mut shadow).unwrap();
    assert_eq!(shadow, [0x81, 126, 255, 248, 36, 1, 0, 0x81]);
    let prev = shadow;
    let mut bad: Image = task.fallback;
    bad[1..5].copy_from_slice(&32768i32.to_le_bytes());
    assert_eq!(plan.stage(&bad, &base, &mut shadow), Err(MapFault::Value));
    bad[0] = 2;
    assert_eq!(plan.stage(&bad, &base, &mut shadow), Err(MapFault::Value));
    assert_eq!(
        plan.stage(&task.fallback, &base[..7], &mut shadow),
        Err(MapFault::Size)
    );
    assert_eq!(prev, shadow);
    let invalid = |mapping: &[Destination]| OutputPlan::new(&task, 8, mapping).err().unwrap();
    assert_eq!(invalid(&bindings[..2]), MapFault::Missing);
    let mut changed = bindings;
    changed[2].wire = Wire::I16;
    assert_eq!(invalid(&changed), MapFault::Type);
    changed[2] = Destination {
        offset: 2,
        ..bindings[2]
    };
    assert_eq!(invalid(&changed), MapFault::Overlap);
    changed[2] = bindings[1];
    assert_eq!(invalid(&changed), MapFault::Duplicate);
}
