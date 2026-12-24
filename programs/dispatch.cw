// Among eligible jobs pick the earliest due time. Earlier slots win ties.
type Slot = int[0..=4];
struct Job { ready: bool, due: u16 }

fn earlier(job: Job, limit: u16) -> bool {
    return job.ready && job.due < limit;
}

fn choose(jobs: [Job; 4]) -> Slot
    ensures { result != 4 || !(jobs[0].ready || jobs[1].ready || jobs[2].ready || jobs[3].ready) }
{
    var best = 4;
    var due = 65535;
    for i in 0..4 {
        let job = jobs[i];
        if earlier(job, due) || (best == 4 && job.ready) {
            best = i;
            due = job.due;
        }
    }
    return best;
}

entry choose deadline 250us fallback 4;
