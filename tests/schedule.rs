use clockwing_lang::*;

#[test]
fn arithmetic_matches_two_hyperperiods() {
    for ta in 2..=10 {
        for tb in 2..=10 {
            for pa in 0..ta {
                for pb in 0..tb {
                    for ra in [1, ta / 2, ta] {
                        for rb in [1, tb / 2, tb] {
                            let horizon = 2 * ta * tb;
                            let occupied = |t: u32, period: u32, start: u32, len: u32| {
                                (t + period - start) % period < len
                            };
                            let overlaps = (0..horizon)
                                .any(|t| occupied(t, ta, pa, ra) && occupied(t, tb, pb, rb));
                            let g = separation((ta, pa, ra), (tb, pb, rb)).unwrap();
                            assert_eq!(g < 0, overlaps);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn collision_after_first_frame_and_touching_edges() {
    assert_eq!(separation((10, 0, 2), (15, 6, 2)), Some(-1));
    assert_eq!(separation((10, 0, 2), (15, 7, 3)), Some(0));
    assert_eq!(separation((0, 0, 1), (3, 2, 1)), None);
}
