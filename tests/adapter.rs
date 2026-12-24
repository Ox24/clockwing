use clockwing_lang::{
    compile,
    core::{io::*, *},
};

#[test]
fn signed_process_words() {
    let p = compile(include_str!("../examples/thermal.cw")).unwrap();
    let task = p.task(10);
    let mut field = Field {
        source: 0,
        offset: 1,
        wire: Wire::I16,
    };
    let frame = Frame {
        bytes: &[7, 0xf6, 0xff, 0xff, 0xff],
        sequence: 9,
        age: 31,
        valid: true,
    };
    for wire in [Wire::I16, Wire::I32] {
        field.wire = wire;
        let (image, stamp) = snapshot(&task, 9, 2, &[frame], &[field]);
        assert!(!stamp.invalid);
        assert_eq!(p.inputs[0].1.read(&image), -10);
    }
    assert!(snapshot(&task, 9, 2, &[frame], &[]).1.invalid);
    assert!(snapshot(&task, 9, 2, &[frame], &[field, field]).1.invalid);
    for f in [
        Field { source: 1, ..field },
        Field { offset: 2, ..field },
        Field {
            wire: Wire::Bit(1),
            ..field
        },
    ] {
        assert!(snapshot(&task, 9, 2, &[frame], &[f]).1.invalid);
    }
}
#[test]
fn packed_bits_and_supervision() {
    let p = compile(include_str!("../examples/diverter.cw")).unwrap();
    let task = p.task(10);
    let a = Frame {
        bytes: &[0b00101000],
        sequence: 0,
        age: 4,
        valid: true,
    };
    let mut b = Frame { age: 13, ..a };
    let field = Field {
        source: 0,
        offset: 0,
        wire: Wire::Bit(3),
    };
    let mut fields = [
        field,
        Field {
            source: 1,
            wire: Wire::Bit(5),
            ..field
        },
        Field {
            wire: Wire::Bit(6),
            ..field
        },
    ];
    let (image, stamp) = snapshot(&task, 0, 1, &[a, b], &fields);
    assert_eq!(&image[..3], &[1, 1, 0]);
    assert_eq!(stamp.age, 13);
    b.sequence = u32::MAX;
    let (_, s) = snapshot(&task, 0, 1, &[a, b], &fields);
    assert_eq!(
        Machine::new(&task)
            .prepare(&task, &image, s)
            .finish(15)
            .fault,
        Fault::Sequence
    );
    b.valid = false;
    assert!(snapshot(&task, 0, 1, &[a, b], &fields).1.invalid);
    fields[2].wire = Wire::Bit(8);
    assert!(snapshot(&task, 0, 1, &[a, a], &fields).1.invalid);
}
