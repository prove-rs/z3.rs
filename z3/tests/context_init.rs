//! A thread's default context can be configured only before it is first used.

#![cfg(not(target_family = "wasm"))]

use std::thread;

use z3::ast::Int;
use z3::{Config, Context, Error, Solver, with_z3_config};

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
fn init_thread_local_applies_config_once() {
    thread::spawn(|| {
        Context::init_thread_local(&proof_config()).unwrap();
        assert!(proofs_enabled());
        assert_eq!(
            Context::init_thread_local(&Config::new()),
            Err(Error::ContextAlreadyInitialized)
        );
        assert!(proofs_enabled());
    })
    .join()
    .unwrap();
}

#[test]
fn init_thread_local_fails_after_implicit_use() {
    thread::spawn(|| {
        let _x = Int::new_const("x");
        let ctx = Context::thread_local();
        assert_eq!(
            Context::init_thread_local(&Config::new()),
            Err(Error::ContextAlreadyInitialized)
        );
        assert_eq!(
            Context::init_thread_local_from(&ctx),
            Err(Error::ContextAlreadyInitialized)
        );
    })
    .join()
    .unwrap();
}

#[test]
fn init_thread_local_fails_inside_with_config() {
    let result = with_z3_config(
        &Config::new(),
        || Context::init_thread_local(&Config::new()),
    );
    assert_eq!(result, Err(Error::ContextAlreadyInitialized));
}

#[test]
fn with_config_does_not_initialize_the_callers_context() {
    thread::spawn(|| {
        with_z3_config(&Config::new(), || Int::new_const("x").to_string());
        Context::init_thread_local(&proof_config()).unwrap();
        assert!(proofs_enabled());
    })
    .join()
    .unwrap();
}
