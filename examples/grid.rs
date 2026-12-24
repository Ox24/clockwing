//! Full factorial timing design for the paper. All units except n are us.
use clockwing_lang::{analyze, capacity, compile, place, Profile};
fn main() {
    let mut lane = [
        (
            compile(include_str!("diverter.cw")).unwrap(),
            Profile::parse(include_str!("../profiles/pac.host")).unwrap(),
        ),
        (
            compile(include_str!("thermal.cw")).unwrap(),
            Profile::parse(include_str!("../profiles/thermal-slot.host")).unwrap(),
        ),
        (
            compile(include_str!("level.cw")).unwrap(),
            Profile::parse(include_str!("../profiles/level-slot.host")).unwrap(),
        ),
    ];
    println!("period,fresh,jitter,step,epoch,latest,skew,work,local,fixed,retimed,lower,upper,best,margin,capacity,lane_phase,lane_ceiling");
    for t in [250, 1000] {
        lane[0].0.period = t;
        for f in [240, 360, 420, 1200] {
            lane[0].0.fresh = f;
            for j in [0, 20, 60, 120] {
                lane[0].1.jitter = j;
                for k in [1, 2, 4, 8] {
                    lane[0].1.step = k;
                    for s in [-160, -80, -40, 0, 40] {
                        lane[0].1.links[1].epoch = s;
                        for b in [100, 160, 220, 280] {
                            lane[0].1.links[1].latest = b;
                            for r in [0, 15, 40] {
                                lane[0].1.skew = r;
                                let (p, h) = &lane[0];
                                let z = analyze(p, h);
                                let (first, limit) = match place(&lane) {
                                    Ok(m) => (m.phase as i64, m.ceiling),
                                    Err(e) if e.starts_with("no phase") => (-1, 0),
                                    Err(e) => panic!("{e}"),
                                };
                                let w = z.window.as_ref().unwrap();
                                let (lo, hi) = w.band(t, r);
                                let (x, m) = w.best(t);
                                let local = z.response <= p.deadline as i64;
                                println!(
                                    "{t},{f},{j},{k},{s},{b},{r},{},{},{},{},{lo},{hi},{x},{m},{},{first},{limit}",
                                    z.cost,
                                    local as u8,
                                    z.errors.is_empty() as u8,
                                    (local && lo <= hi) as u8,
                                    capacity(p,h)
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
