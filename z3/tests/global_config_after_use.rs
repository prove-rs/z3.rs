//! The global config is per-process, so this file must contain only one test.

#![cfg(not(target_family = "wasm"))]

use z3::ast::Int;
use z3::{Config, Context, Error};

#[test]
fn global_config_cannot_be_set_after_implicit_use() {
    std::thread::spawn(|| Int::new_const("x").to_string())
        .join()
        .unwrap();
    assert_eq!(
        Context::init_global_config(&Config::new()),
        Err(Error::GlobalConfigAlreadyInitialized)
    );
}
