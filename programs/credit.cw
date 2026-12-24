// Transfer a bounded quantity. A refusal retains the previous credit.
type Credit = int[0..=3];
type Amount = int[1..=3];
enum Request { Take(Amount), Give(Amount), Read }
enum Reply { Balance(Credit), Need(Amount), Full, Unavailable }

fn change(request: Request) -> int[-3..=3] {
    return match request {
        Request.Take(n) => -n,
        Request.Give(n) => n,
        Request.Read => 0,
    };
}

// Specify the transition in terms of a signed change.
fn accounts(old: Credit, delta: int[-3..=3], reply: Reply, current: Credit) -> bool {
    let target = old + delta;
    return match reply {
        Reply.Balance(n) => n == target && current == n,
        Reply.Need(missing) => target == -missing && current == old,
        Reply.Full => target > 3 && current == old,
        Reply.Unavailable => false,
    };
}

fn transfer(request: Request) -> Reply
    ensures { accounts(credit, change(request), result, after(credit)) }
{
    state credit: Credit = 1;

    match request {
        Request.Take(n) => {
            let left = credit - n;
            if left < 0 { return Reply.Need(-left); }
            credit = left;
        },
        Request.Give(n) => {
            let total = credit + n;
            if total > 3 { return Reply.Full; }
            credit = total;
        },
        Request.Read => {},
    }
    return Reply.Balance(credit);
}

entry transfer sporadic 2ms deadline 500us fallback Reply.Unavailable;
