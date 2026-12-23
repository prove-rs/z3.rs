//! The global config is per-process, so this file must contain only one test.

#![cfg(not(target_family = "wasm"))]

use std::thread;

use z3::ast::Bool;
use z3::{Config, Context, Error, Solver, with_z3_config};

fn proofs_enabled() -> bool {
    let solver = Solver::new();
    solver.assert(Bool::from_bool(false));
    solver.check();
    solver.get_proof().is_some()
}

#[test]
fn global_config_applies_to_every_default_context() {
    // Explicitly configured contexts don't use the global config, so it can still be set.
    with_z3_config(&Config::new(), || assert!(!proofs_enabled()));
    thread::spawn(|| Context::init_thread_local(&Config::new()).unwrap())
        .join()
        .unwrap();

    let mut cfg = Config::new();
    cfg.set_proof_generation(true);
    Context::init_global_config(&cfg).unwrap();
    assert_eq!(
        Context::init_global_config(&Config::new()),
        Err(Error::GlobalConfigAlreadyInitialized)
    );

    assert!(proofs_enabled());
    assert!(thread::spawn(proofs_enabled).join().unwrap());
    with_z3_config(&Config::new(), || assert!(!proofs_enabled()));
}
