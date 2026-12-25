type Page = int[0..=2];

fn select_page(flip: bool) -> Page {
    state active: Page = 0;
    invariant { active != 2 }

    if flip {
        active = if active == 0 { 1 } else { 0 };
    }
    return active;
}
