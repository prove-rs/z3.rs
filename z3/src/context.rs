use log::debug;
use std::cell::OnceCell;
use std::clone::Clone;
use std::ffi::CString;
#[cfg(not(target_family = "wasm"))]
use std::panic::resume_unwind;
use std::rc::Rc;
use std::sync::OnceLock;
#[cfg(not(target_family = "wasm"))]
use std::thread;
use z3_sys::*;

use crate::{Config, ContextHandle, Error};

/// A wrapper around [`Z3_context`] that enforces proper dropping behavior.
/// All high-level code should instead use [`Context`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ContextInternal(pub(crate) Z3_context);

impl ContextInternal {
    pub(crate) fn as_ptr(&self) -> Z3_context {
        self.0
    }
}

impl Drop for ContextInternal {
    fn drop(&mut self) {
        unsafe { Z3_del_context(self.0) };
    }
}

/// Manager of all other Z3 objects, global configuration options, etc.
///
/// An application may use multiple Z3 contexts. Objects created in one context
/// cannot be used in another one. However, several objects may be "translated" from
/// one context to another.
///
/// While it is not safe to access Z3 objects from multiple threads, this library includes
/// a safe structured abstraction for usage of Z3 objects across threads.
/// See [`Synchronized`](crate::Synchronized).
///
/// z3.rs uses an implicit thread-local context by default, which is used in all operations.
/// Most users will not need to create their own contexts or interact with contexts directly.
///
/// To use a context with a customized configuration (e.g. setting timeouts),
/// use [`with_z3_config`](crate::with_z3_config). To configure the default context itself, use
/// [`Context::init_thread_local`] or [`Context::init_global_config`] before any other use of Z3.
///
/// Advanced users (e.g. those performing FFI with other Z3 bindings) can unsafely create their
/// own contexts using [`Context::from_raw`], and then use them with [`with_z3_context`](crate::with_z3_context).
///
/// # See also:
///
/// - [`Config`]
/// - [`with_z3_config`](crate::with_z3_config)
/// - [`with_z3_context`](crate::with_z3_context)
/// - [`Synchronized`](crate::Synchronized)
/// - [`Translate`](crate::Translate)
#[derive(PartialEq, Eq, Debug, Clone)]
pub struct Context {
    pub(crate) z3_ctx: Rc<ContextInternal>,
}
impl Context {
    /// Returns a handle to the default thread-local [`Context`].
    ///
    /// This [`Context`] is used in all z3 operations.
    /// Custom [`Context`]s are supported through [`with_z3_config`](crate::with_z3_config),
    /// which allow for running a closure inside an environment with the provided [`Context`].
    ///
    /// If this thread has no default [`Context`] yet, this creates one, using the [`Config`] from
    /// [`Context::init_global_config`] if there is one.
    ///
    /// # See also:
    /// - [`with_z3_config`](crate::with_z3_config)
    /// - [`Context::init_thread_local`]
    /// - [`Context::init_global_config`]
    pub fn thread_local() -> Context {
        DEFAULT_CONTEXT.with(|cell| {
            cell.get_or_init(|| {
                let params = GLOBAL_CONFIG.get_or_init(Vec::new);
                Context::new(&Config::from_params(params))
            })
            .clone()
        })
    }

    /// Initializes this thread's default [`Context`] from the given [`Config`], for the rest of the
    /// thread's life.
    ///
    /// This is an alternative to [`with_z3_config`](crate::with_z3_config) for programs that want a
    /// single configuration for the whole thread and don't need a separate, scoped [`Context`].
    /// Call it before any other use of Z3 on this thread. To configure every thread at once, use
    /// [`Context::init_global_config`].
    ///
    /// # Errors
    ///
    /// Returns [`Error::ContextAlreadyInitialized`] if this thread already has a default
    /// [`Context`], either from an earlier call or because it was created implicitly by using Z3.
    /// Replacing it would allow objects from two [`Context`]s to be mixed. For the same reason,
    /// this always fails inside [`with_z3_config`](crate::with_z3_config) and
    /// [`with_z3_context`](crate::with_z3_context).
    ///
    /// # Examples
    ///
    /// ```
    /// use z3::{Config, Context, Error, Solver};
    ///
    /// let mut cfg = Config::new();
    /// cfg.set_timeout_msec(5000);
    /// Context::init_thread_local(&cfg).unwrap();
    ///
    /// // This solver has a five-second timeout.
    /// let solver = Solver::new();
    ///
    /// // The context is now in use, so it can't be replaced.
    /// assert_eq!(
    ///     Context::init_thread_local(&cfg),
    ///     Err(Error::ContextAlreadyInitialized)
    /// );
    /// ```
    pub fn init_thread_local(cfg: &Config) -> Result<(), Error> {
        DEFAULT_CONTEXT.with(|cell| {
            if cell.get().is_some() {
                return Err(Error::ContextAlreadyInitialized);
            }
            cell.set(Context::new(cfg))
                .map_err(|_| Error::ContextAlreadyInitialized)
        })
    }

    /// Like [`Context::init_thread_local`], but uses an existing [`Context`], such as one created
    /// with [`Context::from_raw`].
    ///
    /// # Errors
    ///
    /// Returns [`Error::ContextAlreadyInitialized`] if this thread already has a default
    /// [`Context`].
    pub fn init_thread_local_from(ctx: &Context) -> Result<(), Error> {
        DEFAULT_CONTEXT.with(|cell| {
            cell.set(ctx.clone())
                .map_err(|_| Error::ContextAlreadyInitialized)
        })
    }

    /// Sets the [`Config`] used for every default thread-local [`Context`] in this process.
    ///
    /// Call this once, before using Z3 on any thread. Threads that call
    /// [`Context::init_thread_local`] or [`Context::init_thread_local_from`], and closures run by
    /// [`with_z3_config`](crate::with_z3_config) or [`with_z3_context`](crate::with_z3_context),
    /// use what they were given instead.
    ///
    /// This is distinct from [`set_global_param`](crate::set_global_param), which sets Z3's own
    /// global parameters.
    ///
    /// # Errors
    ///
    /// Returns [`Error::GlobalConfigAlreadyInitialized`] if a global [`Config`] was already set, or
    /// if any thread has already created its default [`Context`] implicitly, which fixes the global
    /// [`Config`] to Z3's defaults.
    ///
    /// # Examples
    ///
    /// ```
    /// use z3::{Config, Context, Solver};
    ///
    /// let mut cfg = Config::new();
    /// cfg.set_timeout_msec(5000);
    /// Context::init_global_config(&cfg).unwrap();
    ///
    /// std::thread::spawn(|| {
    ///     // This solver has a five-second timeout.
    ///     let solver = Solver::new();
    /// })
    /// .join()
    /// .unwrap();
    /// ```
    pub fn init_global_config(cfg: &Config) -> Result<(), Error> {
        GLOBAL_CONFIG
            .set(cfg.kvs.clone())
            .map_err(|_| Error::GlobalConfigAlreadyInitialized)
    }

    /// Runs `callback` on a new thread whose default [`Context`] is `self`, blocking until that
    /// thread has terminated.
    ///
    /// A [`Context`] is never swapped out on a live thread, so all Z3 objects on a thread share one
    /// [`Context`]. Bounds on `callback` can't guarantee this alone: they restrict what it
    /// captures and returns, but not what it stores in a `thread_local!`. On its own thread,
    /// `callback` sees separate thread-locals, which are destroyed before this returns.
    #[cfg(not(target_family = "wasm"))]
    pub(crate) fn run_isolated<R: Send>(&self, callback: impl FnOnce() -> R + Send) -> R {
        struct SendContext<'a>(&'a Context);
        // SAFETY: `Context` is not `Send` because its `Rc` and the Z3 context are unsynchronized.
        // The calling thread is blocked in `join` for as long as the new thread exists, so they
        // are never accessed concurrently.
        unsafe impl Send for SendContext<'_> {}
        impl SendContext<'_> {
            // Taking `self` makes the closure capture the wrapper instead of its non-`Send` field.
            fn install(self) {
                Context::init_thread_local_from(self.0)
                    .expect("a new thread has no default context");
            }
        }

        let ctx = SendContext(self);
        thread::scope(|scope| {
            let worker = thread::Builder::new()
                .name("z3-context".to_owned())
                .stack_size(ISOLATED_STACK_SIZE)
                .spawn_scoped(scope, move || {
                    ctx.install();
                    callback()
                })
                .expect("failed to spawn a thread for the Z3 context");
            // This `join` is required for soundness. The implicit one at the end of the scope
            // doesn't wait for thread-local destructors, which may still use the context.
            worker.join()
        })
        .unwrap_or_else(|payload| resume_unwind(payload))
    }

    /// Creates a new Z3 Context using the given configuration.
    pub(crate) fn new(cfg: &Config) -> Context {
        Context {
            z3_ctx: unsafe {
                let p = Z3_mk_context_rc(cfg.z3_cfg).unwrap();
                debug!("new context {p:p}");
                Z3_set_error_handler(p, None);
                Rc::new(ContextInternal(p))
            },
        }
    }

    /// Construct a [`Context`] from a raw [`Z3_context`] pointer. This is mostly useful for
    /// consumers who want to interoperate with Z3 contexts created through other means,
    /// such as the C API or other bindings such as Python.
    ///
    /// # Safety
    ///
    /// The caller must ensure the pointer is valid and not already managed elsewhere.
    ///
    /// The context must not be accessed through other copies of the pointer while another thread
    /// may be using it. [`with_z3_context`](crate::with_z3_context) uses it from a different
    /// thread, so any callbacks registered on it must be safe to run there.
    ///
    /// The caller must also ensure that Z3 objects belonging to the returned [`Context`] (e.g. from
    /// [`Translate::translate`](crate::Translate::translate)) are never used together with objects
    /// belonging to another [`Context`]. Using it only through
    /// [`with_z3_context`](crate::with_z3_context) or [`Context::init_thread_local_from`]
    /// guarantees this.
    ///
    /// # Examples
    ///
    /// ```
    /// use z3::ast::Bool;
    /// use z3_sys::{Z3_mk_config, Z3_del_config, Z3_mk_context_rc};
    /// use z3::Context;
    ///
    /// // Create a raw Z3_config using the low-level API
    /// let cfg = unsafe { Z3_mk_config() }.unwrap();
    /// let raw_ctx = unsafe { Z3_mk_context_rc(cfg) }.unwrap();
    /// let ctx = unsafe { Context::from_raw(raw_ctx) };
    /// // Use `ctx` as usual...
    /// unsafe { Z3_del_config(cfg) };
    /// let b = Bool::from_bool(true);
    /// assert_eq!(b.as_bool(), Some(true));
    /// ```
    pub unsafe fn from_raw(z3_ctx: Z3_context) -> Context {
        debug!("from_raw context {z3_ctx:p}");
        Context {
            z3_ctx: Rc::new(ContextInternal(z3_ctx)),
        }
    }

    pub fn get_z3_context(&self) -> Z3_context {
        self.z3_ctx.as_ptr()
    }

    /// Interrupt a solver performing a satisfiability test, a tactic processing a goal, or simplify functions.
    pub fn interrupt(&self) {
        self.handle().interrupt();
    }

    /// Obtain a handle that can be used to interrupt computation from another thread.
    ///
    /// # See also:
    ///
    /// - [`ContextHandle`]
    /// - [`ContextHandle::interrupt()`]
    pub fn handle(&self) -> ContextHandle<'_> {
        ContextHandle { ctx: self }
    }

    /// Update a global parameter.
    ///
    /// # See also
    ///
    /// - [`Context::update_bool_param_value()`]
    pub fn update_param_value(&mut self, k: &str, v: &str) {
        let ks = CString::new(k).unwrap();
        let vs = CString::new(v).unwrap();
        unsafe { Z3_update_param_value(self.z3_ctx.as_ptr(), ks.as_ptr(), vs.as_ptr()) };
    }

    /// Update a global parameter.
    ///
    /// This is a helper function.
    ///
    /// # See also
    ///
    /// - [`Context::update_param_value()`]
    pub fn update_bool_param_value(&mut self, k: &str, v: bool) {
        self.update_param_value(k, if v { "true" } else { "false" });
    }
}

impl ContextHandle<'_> {
    /// Interrupt a solver performing a satisfiability test, a tactic processing a goal, or simplify functions.
    pub fn interrupt(&self) {
        unsafe {
            Z3_interrupt(self.ctx.z3_ctx.as_ptr());
        }
    }
}

unsafe impl Sync for ContextHandle<'_> {}
unsafe impl Send for ContextHandle<'_> {}

/// Stack size for [`Context::run_isolated`]. Z3 can recurse deeply, so this matches the usual size
/// for a main thread instead of Rust's smaller default for spawned threads.
#[cfg(not(target_family = "wasm"))]
const ISOLATED_STACK_SIZE: usize = 8 * 1024 * 1024;

/// Parameters for implicitly created default contexts. Fixed on first use.
static GLOBAL_CONFIG: OnceLock<Vec<(CString, CString)>> = OnceLock::new();

thread_local! {
    /// Write-once: replacing a context that is in use would allow mixing objects from both.
    static DEFAULT_CONTEXT: OnceCell<Context> = const { OnceCell::new() };
}
