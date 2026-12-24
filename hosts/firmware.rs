//! Freestanding ARM experiment, with a closed ABI for the synthetic inputs.
//! The emulator supplies two aligned buffers. There is no startup code.
#![no_std]
#![no_main]
use unit::kernel::domain::*;

const N: usize = 32;
type Input = [u32; 32];
type Output = [u32; 12];
const NONE: u64 = u64::MAX;

#[panic_handler]
fn abort(_: &core::panic::PanicInfo) -> ! {
    // The test runner fails a panic, a fault or a missing return.
    loop {
        core::hint::spin_loop();
    }
}

fn wide(a: &Input, i: usize) -> u64 {
    u64::from(a[i]) | (u64::from(a[i + 1]) << 32)
}
fn job(a: &Input, i: usize) -> Id {
    Id {
        job: wide(a, i),
        session: a[i + 2],
    }
}

fn status(s: Stop) -> u32 {
    match s {
        Stop::Locked => 2,
        Stop::MissingReceipt => 3,
        Stop::UnexpectedReceipt => 4,
        Stop::WrongReceipt => 5,
        Stop::LateReceipt => 6,
        Stop::BadTime => 7,
        Stop::Wake => 8,
        Stop::Work => 9,
        Stop::Image => 10,
        Stop::Incoherent => 11,
        Stop::Exhausted => 12,
        Stop::Restart => 13,
    }
}

#[inline(never)]
#[no_mangle]
fn step(controller: &mut Controller<'_>, row: &Input, out: &mut Output) {
    let id = job(row, 3);
    let flag = row[14];
    let health = Health {
        link_up: flag & 1 != 0,
        complete: flag & 2 != 0,
        working_counter: row[13],
        stations: row[12],
        all_operational: flag & 4 != 0,
        synchronized: flag & 8 != 0,
        coherent: flag & 16 != 0,
    };
    let tags = [16, 22].map(|i| Source {
        id: job(row, i),
        nominal_ns: wide(row, i + 3),
        healthy: row[i + 5] == 1,
    });
    let mut image = [0u8; 16];
    for (i, w) in row[28..].iter().enumerate() {
        image[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    let mut shadow = [0u8; 16];
    let input = Snapshot {
        id,
        read_ns: wide(row, 6),
        health,
        sources: &tags[..(row[15] as usize).min(2)],
        domain: &image[..unit::DOMAIN_BYTES],
    };
    let offer = controller.offer(input, &mut shadow[..unit::DOMAIN_BYTES], || {
        core::hint::black_box(wide(row, 8))
    });
    out.fill(0);
    out[10] = core::mem::size_of::<Controller<'_>>() as u32;
    out[11] = unit::kernel::WORKSPACE as u32;
    let a = match offer {
        Ok(v) => v,
        Err(e) => {
            out[0] = status(e);
            return;
        }
    };
    out[1] = a.fault as u32;
    out[2] = a.input_age_us.unwrap_or(u32::MAX);
    let receipt = wide(row, 10);
    if receipt == NONE {
        controller.stop();
        out[3] = status(Stop::MissingReceipt);
    } else if let Err(e) = controller.handed(a.id, receipt) {
        out[3] = status(e);
    }
    for (i, word) in shadow.chunks_exact(4).enumerate() {
        out[4 + i] = u32::from_le_bytes([word[0], word[1], word[2], word[3]]);
    }
    out[8] = a.until_ns as u32;
    out[9] = (a.until_ns >> 32) as u32;
}

/// r0, r1 and r2 supply an aligned read-only input, a separate writable
/// output and row count. The caller preinitializes the writable array.
#[no_mangle]
pub extern "C" fn batch(input: &[Input; N], output: &mut [Output; N], count: u32) -> u32 {
    if count == 0 || count > N as u32 || unit::DOMAIN_BYTES > 16 || unit::SOURCE_COUNT > 2 {
        return 1;
    }
    let Ok(layout) = unit::device() else {
        return 2;
    };
    let first = job(&input[0], 0);
    let mut vm = layout.start(first);
    let mut session = first.session;
    for i in 0..count as usize {
        let id = job(&input[i], 0);
        if id.session != session {
            if vm.rearm(id).is_err() {
                return 3;
            }
            session = id.session;
        }
        if vm.expected().is_some_and(|x| x != id) {
            return 4;
        }
        step(&mut vm, &input[i], &mut output[i]);
    }
    0
}
