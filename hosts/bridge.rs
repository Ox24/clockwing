//! C boundary for a single generated domain crate called "unit".
//! The caller supplies pointer validity, allocation extents, correct ABI,
//! serial use, exclusive access to each output and no callback reentry.
//! No Rust reference escapes a call. No drivers or user code run here
//! except for the caller's bounded final timestamp callback.
#![deny(unsafe_op_in_unsafe_fn)]
use std::{ffi::c_void, mem::size_of, ptr, slice};
use unit::kernel::domain::*;

type Instance = Controller<'static>;
type Clock = extern "C" fn(*mut c_void) -> u64;
const ABI: u32 = 1;
const BAD: i32 = -1;

#[repr(C)]
pub struct Info {
    abi: u32,
    domain_bytes: u32,
    sources: u32,
    stations: u32,
    expected_counter: u32,
    period_us: u32,
    phase_us: u32,
    jitter_us: u32,
    prepare_us: u32,
    tail_us: u32,
    latch_us: u32,
    uncertainty_us: u32,
    vm_bytes: u32,
    controller_bytes: u32,
    marker: u32,
}

#[repr(C)]
pub struct Sample {
    job: u64,
    read_ns: u64,
    session: u32,
    stations: u32,
    working_counter: u32,
    flags: u32,
}
#[repr(C)]
pub struct Tag {
    job: u64,
    nominal_ns: u64,
    session: u32,
    healthy: u32,
}
#[repr(C)]
pub struct Output {
    job: u64,
    gate_ns: u64,
    until_ns: u64,
    session: u32,
    fault: u32,
    reject: u32,
    index: u32,
    input_age_us: u32,
    age_valid: u32,
}

fn status(s: Stop) -> i32 {
    match s {
        Stop::Locked => -2,
        Stop::MissingReceipt => -3,
        Stop::UnexpectedReceipt => -4,
        Stop::WrongReceipt => -5,
        Stop::LateReceipt => -6,
        Stop::BadTime => -7,
        Stop::Wake => -8,
        Stop::Work => -9,
        Stop::Image => -10,
        Stop::Incoherent => -11,
        Stop::Exhausted => -12,
        Stop::Restart => -13,
    }
}

fn rejected(reason: Option<Reject>) -> (u32, u32) {
    let Some(s) = reason else { return (0, 0) };
    match s {
        Reject::Link => (1, 0),
        Reject::Stations => (2, 0),
        Reject::Operational => (3, 0),
        Reject::Incomplete => (4, 0),
        Reject::WorkingCounter => (5, 0),
        Reject::Synchronization => (6, 0),
        Reject::Generation => (7, 0),
        Reject::SourceCount => (8, 0),
        Reject::SourceHealth(k) => (9, k.into()),
        Reject::SourceGeneration(k) => (10, k.into()),
        Reject::SourceTime(k) => (11, k.into()),
        Reject::Resolution(k) => (12, k.into()),
        Reject::Response(k) => (13, k.into()),
    }
}

/// # Safety
/// info is null or writable and aligned for Info.
#[no_mangle]
pub unsafe extern "C" fn cw_describe(abi: u32, info: *mut Info) -> i32 {
    if abi != ABI || info.is_null() {
        return BAD;
    }
    let v = Info {
        abi: ABI,
        domain_bytes: unit::DOMAIN_BYTES as u32,
        sources: unit::SOURCE_COUNT as u32,
        stations: unit::STATIONS,
        expected_counter: unit::WORKING_COUNTER,
        period_us: unit::PERIOD,
        phase_us: unit::PHASE,
        jitter_us: unit::JITTER_US,
        prepare_us: unit::PREPARE_US,
        tail_us: unit::TASK.commit,
        latch_us: unit::LATCH_US,
        uncertainty_us: unit::UNCERTAINTY_US,
        vm_bytes: unit::kernel::WORKSPACE as u32,
        controller_bytes: size_of::<Instance>() as u32,
        marker: unit::MARKER.map_or(u32::MAX, |(byte, bit)| 8 * u32::from(byte) + u32::from(bit)),
    };
    unsafe {
        info.write(v);
    }
    0
}

#[no_mangle]
pub extern "C" fn cw_create(abi: u32, session: u32, first_job: u64) -> *mut c_void {
    if abi != ABI {
        return ptr::null_mut();
    }
    let Ok(plan) = unit::device() else {
        return ptr::null_mut();
    };
    Box::into_raw(Box::new(plan.start(Id {
        session,
        job: first_job,
    })))
    .cast()
}

/// # Safety
/// handle is null or a live pointer returned by this library's cw_create.
/// The pointer becomes invalid immediately. Destroy exactly once.
#[no_mangle]
pub unsafe extern "C" fn cw_destroy(handle: *mut c_void) {
    if !handle.is_null() {
        drop(unsafe { Box::from_raw(handle.cast::<Instance>()) });
    }
}

/// # Safety
/// A non-null handle is an exclusive live instance from this library. Each
/// non-null argument has the extent and alignment declared in clockwing.h.
/// input and shadow have width bytes, sources has count valid entries.
/// Output buffers do not alias anything else. The callback must return
/// normally without accessing the instance or any borrowed buffers.
#[no_mangle]
pub unsafe extern "C" fn cw_scan(
    handle: *mut c_void,
    sample: *const Sample,
    sources: *const Tag,
    count: usize,
    input: *const u8,
    width: usize,
    shadow: *mut u8,
    clock_fn: Option<Clock>,
    context: *mut c_void,
    offer: *mut Output,
) -> i32 {
    let Some(vm) = (unsafe { handle.cast::<Instance>().as_mut() }) else {
        return BAD;
    };
    if input.is_null()
        || shadow.is_null()
        || offer.is_null()
        || width != unit::DOMAIN_BYTES
        || count > 32
        || (count != 0 && sources.is_null())
    {
        vm.stop();
        return BAD;
    }
    let (Some(s), Some(clock)) = ((unsafe { sample.as_ref() }), clock_fn) else {
        vm.stop();
        return BAD;
    };
    if s.flags & !31 != 0 {
        vm.stop();
        return BAD;
    }
    let id = Id {
        session: s.session,
        job: s.job,
    };
    let health = Health {
        link_up: s.flags & 1 != 0,
        complete: s.flags & 2 != 0,
        working_counter: s.working_counter,
        stations: s.stations,
        all_operational: s.flags & 4 != 0,
        synchronized: s.flags & 8 != 0,
        coherent: s.flags & 16 != 0,
    };
    let mut tags = [Source {
        id,
        nominal_ns: 0,
        healthy: false,
    }; unit::SOURCE_COUNT];
    let refs = if count == 0 {
        &[][..]
    } else {
        unsafe { slice::from_raw_parts(sources, count) }
    };
    // A count mismatch remains an in-band metadata fault. No tag outside
    // either array can be read. For a local-only plan use a distinct dummy.
    for (dst, src) in tags.iter_mut().zip(refs) {
        *dst = Source {
            id: Id {
                session: src.session,
                job: src.job,
            },
            nominal_ns: src.nominal_ns,
            healthy: src.healthy == 1,
        };
    }
    let extra = [Source {
        id,
        nominal_ns: 0,
        healthy: false,
    }];
    let actual: &[Source] = if count == unit::SOURCE_COUNT {
        &tags
    } else if unit::SOURCE_COUNT == 0 {
        &extra
    } else {
        &[]
    };
    let domain = unsafe { slice::from_raw_parts(input, width) };
    // C may supply uninitialized shadow storage. Initialize the bytes
    // before lending them to safe Rust. Failure never grants a send.
    unsafe {
        shadow.write_bytes(0, width);
    }
    let out = unsafe { slice::from_raw_parts_mut(shadow, width) };
    let snapshot = Snapshot {
        id,
        read_ns: s.read_ns,
        health,
        sources: actual,
        domain,
    };
    let a = match vm.offer(snapshot, out, || clock(context)) {
        Ok(v) => v,
        Err(e) => return status(e),
    };
    let (reject, index) = rejected(a.rejected);
    let value = Output {
        job: a.id.job,
        gate_ns: a.gate_ns,
        until_ns: a.until_ns,
        session: a.id.session,
        fault: a.fault as u32,
        reject,
        index,
        input_age_us: a.input_age_us.unwrap_or(0),
        age_valid: u32::from(a.input_age_us.is_some()),
    };
    unsafe {
        offer.write(value);
    }
    0
}

/// # Safety
/// Non-null handle is an exclusive live instance from this library.
#[no_mangle]
pub unsafe extern "C" fn cw_handed(
    handle: *mut c_void,
    session: u32,
    job: u64,
    completed: u64,
) -> i32 {
    let Some(vm) = (unsafe { handle.cast::<Instance>().as_mut() }) else {
        return BAD;
    };
    vm.handed(Id { session, job }, completed)
        .map_or_else(status, |_| 0)
}

/// # Safety
/// Non-null handle is an exclusive live instance from this library.
#[no_mangle]
pub unsafe extern "C" fn cw_stop(handle: *mut c_void) -> i32 {
    let Some(vm) = (unsafe { handle.cast::<Instance>().as_mut() }) else {
        return BAD;
    };
    vm.stop();
    0
}

/// # Safety
/// Non-null handle is an exclusive live instance from this library.
/// The caller has supervised the restart and cleared residual commands.
#[no_mangle]
pub unsafe extern "C" fn cw_rearm(handle: *mut c_void, session: u32, job: u64) -> i32 {
    let Some(vm) = (unsafe { handle.cast::<Instance>().as_mut() }) else {
        return BAD;
    };
    vm.rearm(Id { session, job }).map_or_else(status, |_| 0)
}
