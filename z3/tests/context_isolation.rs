//! All Z3 objects on a thread must belong to the same context.

#![cfg(not(target_family = "wasm"))]

use std::cell::RefCell;
use std::panic::{AssertUnwindSafe, catch_unwind};

use z3::ast::Int;
use z3::{Config, Context, Solver, with_z3_config, with_z3_context};

thread_local! {
    static STASH: RefCell<Option<Int>> = const { RefCell::new(None) };
}

fn proof_config() -> Config {
    let mut cfg = Config::new();
    cfg.set_proof_generation(true);
    cfg
}

/// Whether the current context was configured with [`proof_config`].
fn proofs_enabled() -> bool {
    let solver = Solver::new();
    solver.assert(z3::ast::Bool::from_bool(false));
    solver.check();
    solver.get_proof().is_some()
}

#[test]
fn objects_cannot_escape_through_a_thread_local() {
    with_z3_config(&Config::new(), || {
        STASH.set(Some(Int::new_const("foreign")));
    });
    assert!(STASH.take().is_none());
}

#[test]
fn objects_cannot_enter_through_a_thread_local() {
    STASH.set(Some(Int::new_const("outer")));
    with_z3_config(&Config::new(), || assert!(STASH.take().is_none()));
    assert!(STASH.take().is_some());
}

#[test]
fn panic_propagates_and_keeps_the_callers_context() {
    let before = Context::thread_local();
    let payload = catch_unwind(AssertUnwindSafe(|| {
        with_z3_config(&Config::new(), || panic!("from callback"));
    }))
    .unwrap_err();
    assert_eq!(payload.downcast_ref(), Some(&"from callback"));
    assert_eq!(Context::thread_local(), before);
}

#[test]
fn callback_can_borrow_and_nest() {
    let mut log = vec![];
    with_z3_config(&proof_config(), || {
        log.push(proofs_enabled());
        with_z3_config(&Config::new(), || log.push(proofs_enabled()));
        log.push(proofs_enabled());
    });
    assert_eq!(log, [true, false, true]);
}

#[test]
fn with_context_uses_the_given_context() {
    let ptr = Context::thread_local().get_z3_context().as_ptr() as usize;
    let inner = with_z3_context(&Context::thread_local(), || {
        Context::thread_local().get_z3_context().as_ptr() as usize
    });
    assert_eq!(inner, ptr);
}
