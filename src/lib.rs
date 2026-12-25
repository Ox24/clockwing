//! Clockwing compiler, verifier and offline host.
pub use clockwing_core as core;
mod audit;
mod bus;
pub mod domain;
pub use bus::bus;
#[cfg(target_arch = "wasm32")]
mod browser;
mod compiler;
pub mod guard;
pub use audit::audit;
mod vc;
pub use vc::vc;
mod schedule;
pub mod system;
pub use schedule::{place, schedule, separation, Placement};
mod emit;
mod object;
mod wasm;
pub use object::words;
pub use wasm::wasm;
pub mod contract;
pub mod project;
mod smt;
pub use smt::{smt, witness};
mod replay;
pub use emit::{lean, rust};
pub use replay::replay;
pub mod lookback;
mod reach;
pub mod refine;
pub mod route;
mod timing;
pub use compiler::{
    append_tests, check_definitions, compare_return, compile, evaluate, failing_test,
    format_source, inspect, simulate, test_program, trace_calls, FailingTest, FunctionCost,
    Instance, Program, Release, Simulation,
};
pub use reach::{prove, Coverage};
pub use timing::{analyze, capacity, Link, Profile, Report, Window};

pub type Check<T> = Result<T, String>;
