//! Full factorial timing design for the paper. All units except n are us.
use clockwing_lang::{analyze, capacity, compile, Profile};
fn main() {
    let mut p = compile(include_str!("diverter.cw")).unwrap();
    let mut h = Profile::parse(include_str!("../profiles/pac.host")).unwrap();
    println!("period,fresh,jitter,step,epoch,latest,skew,work,local,fixed,retimed,lower,upper,best,margin,capacity");
    for t in [250, 1000] {
        p.period = t;
        for f in [240, 360, 420, 1200] {
            p.fresh = f;
            for j in [0, 20, 60, 120] {
                h.jitter = j;
                for k in [1, 2, 4, 8] {
                    h.step = k;
                    for s in [-160, -80, -40, 0, 40] {
                        h.links[1].epoch = s;
                        for b in [100, 160, 220, 280] {
                            h.links[1].latest = b;
                            for r in [0, 15, 40] {
                                h.skew = r;
                                let z = analyze(&p, &h);
                                let w = z.window.as_ref().unwrap();
                                let (lo, hi) = w.band(t, r);
                                let (x, m) = w.best(t);
                                let local = z.response <= p.deadline as i64;
                                println!(
                                    "{t},{f},{j},{k},{s},{b},{r},{},{},{},{},{lo},{hi},{x},{m},{}",
                                    z.cost,
                                    local as u8,
                                    z.errors.is_empty() as u8,
                                    (local && lo <= hi) as u8,
                                    capacity(&p, &h)
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
