use std::fmt;

use z3::ast::Int;
use z3::{Context, PrepareSynchronized, Translate};

struct Wrapper(Int);

unsafe impl Translate for Wrapper {
    fn translate(&self, dest: &Context) -> Self {
        Wrapper(self.0.translate(dest))
    }
}

impl fmt::Debug for Wrapper {
    fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result {
        panic!("user code must not see objects in the private context");
    }
}

#[test]
fn debug_does_not_expose_the_private_context() {
    let sync = Wrapper(Int::new_const("x")).synchronized();
    assert_eq!(format!("{sync:?}"), "Synchronized(..)");
}
