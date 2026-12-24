use clockwing_lang::{
    compile,
    core::{image::Object, *},
    words, Profile,
};

fn check(src: &str) {
    let p = compile(src).unwrap();
    let h = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    let mut image = words(&p, &h).unwrap();
    let n = p.code.len();
    assert_eq!(image.len(), 7 + 4 * n);
    assert_eq!(&image[0].to_le_bytes(), b"CWV1");
    // Use a single monomorphization for arbitrary compiler outputs.
    image[6] = SLOTS as u32;
    for _ in n..SLOTS {
        image.extend([4, 0, 0, 0]);
    }
    let decoded = Object::<SLOTS>::expand(&image);
    let task = decoded.task();
    assert_eq!(task.code[..n], p.code);
    assert_eq!(task.fallback, p.fallback);
    assert_eq!(task.initial, p.initial);
    assert_eq!(
        (task.deadline, task.fresh, task.commit),
        (p.deadline, p.fresh, h.commit)
    );
    assert_eq!((decoded.period, decoded.phase), (p.period, h.phase));
}

#[test]
fn all_operations_addresses_and_signed_limits_round_trip() {
    check(
        "task Imagery period 10000 deadline 10000 fresh 10000
input x : int[-7, 8] at 124
input ok : bool at 0
state accum : int[-99, 99] = -21
output once : bool at 127 fallback true
output y : int[-2147483648, 2147483647] at 123 fallback -2147483648
requires ok || x != 1
let b = x >= -1 && x <= 2 && !(x < -7 || x > 3)
let z = (x + 5 - 8) * 2 / -3
let extreme = select(b, -2147483648, 2147483647)
next accum = max(-17, min(5, z))
write y = extreme
write once = accum == 3
assert z != 4 || true
ensures result(y) == extreme",
    );
    for src in [
        include_str!("../examples/level.cw"),
        include_str!("../examples/limit.cw"),
        include_str!("../examples/diverter.cw"),
        include_str!("../examples/envelope.cw"),
        include_str!("../examples/thermal.cw"),
        include_str!("../timed/settle.cw"),
    ] {
        check(src);
    }
}

#[test]
fn malformed_constants_fail_expansion() {
    let p = compile(
        "task Lamp period 250 deadline 120 fresh 120
output lamp : bool at 127 fallback false
write lamp = true",
    )
    .unwrap();
    let h = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    let valid = words(&p, &h).unwrap();
    let object = Object::<2>::expand(&valid);
    assert_eq!(object.task().code, p.code);
    for (index, value) in [
        (0, 0),
        (1, 0),
        (2, 250),
        (3, 251),
        (4, 0),
        (5, 121),
        (6, 3),
        (7, 255),
        (11, 8 + 256 * 127 + 65536),
        (11, 9 + 256 * 127),
        (14, 2),
    ] {
        let mut broken = valid.clone();
        broken[index] = value;
        assert!(
            std::panic::catch_unwind(|| Object::<2>::expand(&broken)).is_err(),
            "{index}"
        );
    }
}

#[test]
fn snapshot_marker_is_canonical_and_last_cells_are_private() {
    let p = compile(include_str!("../timed/settle.cw")).unwrap();
    let h = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    let words = words(&p, &h).unwrap();
    assert_eq!(&words[7..11], &[13, 10, 10, 106]);
    assert_eq!(Object::<43>::expand(&words).task().code, p.code);
    for (pos, value) in [
        (7, 13 + 256),
        (8, 11),
        (10, 171),
        (10, u32::MAX),
        (9, 180),
        (9, u32::MAX),
        (10, 1),
        (11, 13),
        (15, 3 + 256 * 14),
        (19, 3 + 256 * 15),
        (87, 7 + 256 * 14 + 65536 * 18),
    ] {
        let mut bad = words.clone();
        bad[pos] = value;
        assert!(
            std::panic::catch_unwind(|| Object::<43>::expand(&bad)).is_err(),
            "{pos}"
        );
    }
}
