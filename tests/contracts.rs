use clockwing_lang::*;
const H: &str = include_str!("../profiles/local.host");
const P: &str = "task B period 500 deadline 500 fresh 500
input up : bool at 0
output led : bool at 0 fallback true
state previous : bool = false
requires up
next previous = up
write led = previous
ensures result(previous) && result(led) == previous";

#[test]
fn contracts_refer_to_old_and_staged_values() {
    let p = compile(P).unwrap();
    let c = prove(&p, 4).unwrap();
    assert_eq!((c.states, c.transitions, c.refused), (2, 4, 2));
    let h = Profile::parse(H).unwrap();
    assert_eq!(
        replay(&p, &h, "0 0 1 0 1 50 1\n1 1 1 0 1 50 0").unwrap(),
        "cycle fault led @previous\n0 Ok 0 1\n1 Precondition 1 0\n"
    );
    let bad = compile(&P.replace("result(led) == previous", "result(led)")).unwrap();
    assert!(prove(&bad, 8).unwrap_err().contains("Postcondition"));
    assert!(replay(&bad, &h, "0 0 1 0 1 50 1")
        .unwrap()
        .contains("Postcondition 1 0"));
}
#[test]
fn bad_contracts() {
    assert!(prove(
        &compile(&P.replace("requires up", "requires false")).unwrap(),
        10
    )
    .unwrap_err()
    .contains("no permitted"));
    for s in [
        P.replace("requires up", "requires result(led)"),
        P.replace("result(led)", "result(up)"),
        P.replace("ensures", "requires"),
        P.to_string() + "\nassert true",
    ] {
        assert!(compile(&s).is_err());
    }
}
#[test]
fn large_limit_contract() {
    let p = compile(include_str!("../examples/limit.cw")).unwrap();
    let h = Profile::parse(H).unwrap();
    let s = replay(&p, &h, include_str!("../traces/limit.trace")).unwrap();
    assert_eq!(
        s,
        "cycle fault command\n0 Ok -200\n1 Ok 100\n2 Ok 150\n3 Precondition 0\n"
    );
    assert!(prove(&p, 100).unwrap_err().contains("INCONCLUSIVE"));
    assert_eq!(smt(&p).matches("(check-sat)").count(), 2);
}
