#![cfg(not(target_family = "wasm"))]

use std::hint::black_box;
use std::thread;

use z3::{Config, Context, with_z3_config_on, with_z3_context_on};

#[test]
fn builder_configures_the_callbacks_thread() {
    const MIB: usize = 1024 * 1024;
    let builder = thread::Builder::new()
        .name("custom".to_owned())
        .stack_size(64 * MIB);
    let name = with_z3_config_on(builder, &Config::new(), || {
        // Overflows the default stack.
        black_box([1u8; 16 * MIB]);
        thread::current().name().map(str::to_owned)
    })
    .unwrap();
    assert_eq!(name.as_deref(), Some("custom"));
}

#[test]
fn with_context_on_uses_the_given_context() {
    let address = || Context::thread_local().get_z3_context().as_ptr() as usize;
    let inner =
        with_z3_context_on(thread::Builder::new(), &Context::thread_local(), address).unwrap();
    assert_eq!(inner, address());
}
