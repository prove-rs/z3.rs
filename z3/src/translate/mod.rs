use crate::Context;
use crate::ast::Ast;
use z3_sys::Z3_translate;

pub mod synchronization;

/// Represents types that depend on a [`Context`] and can be translated to another [`Context`].
///
/// # Safety
///
/// Implementations of this trait must ensure that the `translate` method
/// translates _all_ contained z3 data into the new `Context`.
///
/// Implementations must also not let z3 data belonging to `dest` escape other than through the
/// returned value. In particular, neither `translate` nor the type's [`Drop`] impl may store a
/// clone of it elsewhere (e.g. in a `thread_local!`). [`Synchronized`](crate::Synchronized) keeps
/// its contents in a private [`Context`] and drops them there, possibly on another thread, so an
/// escaped object could be used with the wrong [`Context`] or from two threads at once.
pub unsafe trait Translate {
    fn translate(&self, dest: &Context) -> Self;
}

unsafe impl<T: Translate> Translate for Vec<T> {
    fn translate(&self, dest: &Context) -> Self {
        self.iter().map(|t| t.translate(dest)).collect()
    }
}

unsafe impl<T: Ast> Translate for T {
    fn translate(&self, dest: &Context) -> Self {
        unsafe {
            Self::wrap(dest, {
                Z3_translate(
                    self.get_ctx().z3_ctx.as_ptr(),
                    self.get_z3_ast(),
                    dest.z3_ctx.as_ptr(),
                )
                .unwrap()
            })
        }
    }
}
