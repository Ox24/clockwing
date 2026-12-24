// Among eligible jobs pick the earliest due time. Earlier slots win ties.
type Slot = int[0..=4];
struct Job { ready: bool, due: u16 }

fn earlier(job: Job, limit: int[0..=65536]) -> bool {
    return job.ready && job.due < limit;
}

fn first(jobs: [Job; 4], slot: Slot, chosen: Job) -> bool {
    return chosen.ready && all i in 0..4 {
        !jobs[i].ready || chosen.due < jobs[i].due ||
        (chosen.due == jobs[i].due && slot <= i)
    };
}

fn choose(jobs: [Job; 4]) -> Slot
    ensures { (result != 4) == any job in jobs { job.ready } }
    ensures { result == 4 || first(jobs, result, jobs[result]) }
{
    var best = 4;
    // One beyond the largest representable due time includes 65535.
    var due = 65536;
    for i in 0..4 {
        let job = jobs[i];
        if earlier(job, due) {
            best = i;
            due = job.due;
        }
    }
    return best;
}

entry choose deadline 250us fallback 4;
