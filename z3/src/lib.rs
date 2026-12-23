//! # Z3
//!
//! Z3 is a theorem prover [from Microsoft Research](https://github.com/Z3Prover/z3/).
//!
//! This library aims to provide an idiomatic Rust wrapper around Z3.
//!
//! # Basic Usage
//!
//! The simplest way to use Z3 is to build a formula (also known as an [`Ast`](ast::Ast))
//! and use Z3's [`Solver`] to find solutions to it.
//!
//! This example walks through the process of expressing a simple math problem in the language of
//! SMT, asserting it into a Solver, and extracting answers from it. Z3 can encode much more varied
//! and complex problems than this example shows (and some of these features are supported by
//! the Rust bindings), but this covers the absolute basics.
//!
//! Consider the following problem:
//!
//! > Three friends, named Alice, Bob, and Charlie, wish to divide 30 apples amongst themselves,
//! > subject to the following constraints:
//! > - Everyone must get at least one apple.
//! > - All apples must be accounted for.
//! > - Alice must receive at least 5 apples.
//! > - Bob must receive an even number of apples.
//! > - Charlie must get at least as many apples as Bob.
//! > - The number of apples Alice receives must be exactly 3 times more than the number Charlie receives.
//! >
//! > What are the possible distributions of apples they could make?
//!
//! To express this in Z3, we define symbolic [`Int`](ast::Int) [`Ast`](ast::Ast)s representing the number
//! of apples each friend has, and [`assert`](Solver::assert) the constraints of the problem into a [`Solver`].
//! We can then query the [`Solver`] for a solution:
//!
//! ```
//!  # use z3::Solver;
//!  # use z3::ast::{Bool, Int};
//!  // define Int values representing the number of apples each friend has
//!  let alice = Int::fresh_const("alice");
//!  let bob = Int::fresh_const("bob");
//!  let charlie = Int::fresh_const("charlie");
//!  // instantiate a Solver
//!  let solver = Solver::new();
//!  // encode the constraints of the problem as Bool-valued Asts
//!  // and assert them in the solver
//!  solver.assert((&alice + &bob + &charlie).eq(30));
//!  solver.assert(alice.gt(0));
//!  solver.assert(bob.gt(0));
//!  solver.assert(charlie.gt(0));
//!  solver.assert(alice.ge(5));
//!  solver.assert((&bob % 2).eq(0));
//!  solver.assert(charlie.ge(&bob));
//!  solver.assert(alice.eq(&charlie * 3));
//!  // iterate over the solutions to our variables
//!  for solution in solver
//!      .solutions([alice, bob, charlie], false)
//!      // we use take to ensure that this loop terminates in case there are very many solutions
//!      .take(100) {
//!      // extract concrete values for each modeled Int Ast
//!      let solution: Vec<u64> = solution.iter().map(Int::as_u64).map(Option::unwrap).collect();
//!      let alice = solution[0];
//!      let bob = solution[1];
//!      let charlie = solution[2];
//!      println!("alice: {alice}, bob: {bob}, charlie: {charlie}");
//!      // check that the concrete values match the constraints we gave the solver
//!      assert_eq!(alice + bob + charlie, 30);
//!      assert!(alice >= 5);
//!      assert_eq!(bob % 2, 0);
//!      assert!(charlie >= bob);
//!      assert_eq!(alice, charlie * 3);
//!  }
//! ```
//!
//! In this case, there are 2 solutions, and the above snippet gives the following
//! output:
//! > `alice: 21, bob: 2, charlie: 7`
//! >
//! > `alice: 18, bob: 6, charlie: 6`
//!
#![allow(clippy::unreadable_literal)]
#![warn(clippy::doc_markdown)]
#![deny(missing_debug_implementations)]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(docsrs, doc(auto_cfg))]

use std::cell::Cell;
use std::ffi::CString;
#[cfg(not(target_family = "wasm"))]
use std::io;
use std::ptr::NonNull;
#[cfg(not(target_family = "wasm"))]
use std::thread;
use z3_sys::*;
pub use z3_sys::{AstKind, ErrorCode, GoalPrec, SortKind};

pub mod ast;
mod callbacks;
mod config;
mod context;
pub mod datatype_builder;
mod error;
mod fixedpoint;
mod func_decl;
mod func_entry;
mod func_interp;
mod goal;
mod model;
mod ops;
mod optimize;
mod params;
mod pattern;
mod probe;
mod rec_func_decl;
mod solver;
mod sort;
mod statistics;
mod symbol;
mod tactic;
mod translate;
mod version;

pub mod ast_vector;
pub mod quantifier_elimination;

use crate::optimize::ModelHandlerState;
pub use crate::params::{get_global_param, reset_all_global_params, set_global_param};
pub use crate::statistics::{StatisticsEntry, StatisticsValue};
pub use crate::translate::Translate;
pub use crate::translate::synchronization::*;
pub use crate::version::{Version, full_version, version};
pub use ast_vector::AstVector;
pub use context::Context;
pub use datatype_builder::DatatypeAccessor;
pub use error::Error;
pub use solver::Solvable;
/// Configuration used to initialize [logical contexts](Context).
///
/// # See also:
///
/// - [`with_z3_config`]
#[derive(Debug)]
pub struct Config {
    kvs: Vec<(CString, CString)>,
    z3_cfg: Z3_config,
}

/// Handle that can be used to interrupt a computation from another thread.
///
/// # See also:
///
/// - [`Context::interrupt()`]
/// - [`Context::handle()`]
/// - [`ContextHandle::interrupt()`]
#[derive(PartialEq, Eq, Debug)]
pub struct ContextHandle<'ctx> {
    ctx: &'ctx Context,
}

/// Symbols are used to name several term and type constructors.
#[derive(PartialEq, Eq, Clone, Debug)]
pub enum Symbol {
    Int(u32),
    String(String),
}

/// Sorts represent the various 'types' of [`Ast`s](ast::Ast).
//
// Note for in-crate users: Never construct a `Sort` directly; only use
// `Sort::new()` which handles Z3 refcounting properly.
pub struct Sort {
    ctx: Context,
    z3_sort: Z3_sort,
}

/// A struct to represent when two sorts are of different types.
#[derive(Debug)]
pub struct SortDiffers {
    left: Sort,
    right: Sort,
}

/// A struct to represent when an ast is not a function application.
#[derive(Debug)]
pub struct IsNotApp {
    kind: AstKind,
}

/// (Incremental) solver, possibly specialized by a particular tactic or logic.
//
// Note for in-crate users: Never construct a `Solver` directly; only use
// `Solver::new()` which handles Z3 refcounting properly.
pub struct Solver {
    ctx: Context,
    z3_slv: Z3_solver,
}

/// Model for the constraints inserted into the logical context.
//
// Note for in-crate users: Never construct a `Model` directly; only use
// `Model::new()` which handles Z3 refcounting properly.
pub struct Model {
    ctx: Context,
    z3_mdl: Z3_model,
}

/// Context for solving optimization queries.
//
// Note for in-crate users: Never construct an `Optimize` directly; only use
// `Optimize::new()` which handles Z3 refcounting properly.
pub struct Optimize {
    ctx: Context,
    z3_opt: Z3_optimize,
    // Heap-allocated `optimize::ModelHandlerState`; None when no handler is registered.
    // Safety invariant: Some(ptr) implies a valid, live allocation owned by this Optimize.
    handler: Cell<Option<NonNull<ModelHandlerState>>>,
}

/// Context for Horn clause / Datalog solving.
///
/// # See also
///
/// - [`Fixedpoint::add_rule`]
/// - [`Fixedpoint::query`]
pub struct Fixedpoint {
    ctx: Context,
    z3_fp: Z3_fixedpoint,
}

/// Function declaration. Every constant and function have an associated declaration.
///
/// The declaration assigns a name, a sort (i.e., type), and for function
/// the sort (i.e., type) of each of its arguments. Note that, in Z3,
/// a constant is a function with 0 arguments.
///
/// # See also:
///
/// - [`RecFuncDecl`]
//
// Note for in-crate users: Never construct a `FuncDecl` directly; only use
// `FuncDecl::new()` which handles Z3 refcounting properly.
pub struct FuncDecl {
    ctx: Context,
    z3_func_decl: Z3_func_decl,
}

/// Stores the interpretation of a function in a Z3 model.
/// <https://z3prover.github.io/api/html/classz3py_1_1_func_interp.html>
pub struct FuncInterp {
    ctx: Context,
    z3_func_interp: Z3_func_interp,
}

/// The interpretation of a [`FuncDecl`] in a [`Model`].
///
/// A `FuncDecl` with arity 0 (a constant) is always interpreted as an [`ast::Dynamic`], and a
/// `FuncDecl` with arity greater than 0 is always interpreted as a [`FuncInterp`].
///
/// An array-sorted constant may be interpreted as an "as-array" value, e.g.
/// `(_ as-array k!0)`, which refers to the [`FuncInterp`] of another `FuncDecl`. It is still
/// returned as [`Interp::Const`]; use [`Model::get_func_interp`] to resolve it to that
/// [`FuncInterp`].
///
/// # See also:
///
/// - [`Model::get_interp`]
pub enum Interp {
    /// The interpretation of a constant (arity-0 `FuncDecl`).
    Const(ast::Dynamic),
    /// The interpretation of a function (arity > 0 `FuncDecl`).
    Func(FuncInterp),
}

/// Store the value of the interpretation of a function in a particular point.
/// <https://z3prover.github.io/api/html/classz3py_1_1_func_entry.html>
pub struct FuncEntry {
    ctx: Context,
    z3_func_entry: Z3_func_entry,
}

/// Recursive function declaration. Every function has an associated declaration.
///
/// The declaration assigns a name, a return sort (i.e., type), and
/// the sort (i.e., type) of each of its arguments. This is the function declaration type
/// you should use if you want to add a definition to your function, recursive or not.
///
/// This struct can dereference into a [`FuncDecl`] to access its methods.
///
/// # See also:
///
/// - [`RecFuncDecl::add_def`]
// Note for in-crate users: Never construct a `RecFuncDecl` directly; only use
// `RecFuncDecl::new()` which handles Z3 refcounting properly.
pub struct RecFuncDecl {
    ctx: Context,
    z3_func_decl: Z3_func_decl,
}

pub use z3_sys::DeclKind;

/// Build a custom [datatype sort](DatatypeSort).
///
/// Example:
/// ```
/// # use z3::{ DatatypeAccessor, DatatypeBuilder, SatResult, Solver, Sort, ast::{Ast, Datatype, Int}};
/// # let solver = Solver::new();
/// // Like Rust's Option<int> type
/// let option_int = DatatypeBuilder::new("OptionInt")
/// .variant("None", vec![])
/// .variant(
///     "Some",
///     vec![("value", DatatypeAccessor::Sort(Sort::int()))],
/// )
/// .finish()
/// .unwrap();
///
/// // Assert x.is_none()
/// let x = Datatype::new_const("x", &option_int.sort);
/// solver.assert(&option_int.variants[0].tester.apply(&[&x]).as_bool().unwrap());
///
/// // Assert y == Some(3)
/// let y = Datatype::new_const("y", &option_int.sort);
/// let value = option_int.variants[1].constructor.apply(&[&Int::from_i64(3)]);
/// solver.assert(&y._eq(&value.as_datatype().unwrap()));
///
/// assert_eq!(solver.check(), SatResult::Sat);
/// let model = solver.get_model().unwrap();
///
/// // Get the value out of Some(3)
/// let ast = option_int.variants[1].accessors[0].apply(&[&y]);
/// assert_eq!(3, model.eval(&ast.as_int().unwrap(), true).unwrap().as_i64().unwrap());
/// ```
#[derive(Debug)]
pub struct DatatypeBuilder {
    ctx: Context,
    name: Symbol,
    constructors: Vec<(String, Vec<(String, DatatypeAccessor)>)>,
}

/// Inner variant for a custom [datatype sort](DatatypeSort).
#[derive(Debug)]
pub struct DatatypeVariant {
    pub constructor: FuncDecl,
    pub tester: FuncDecl,
    pub accessors: Vec<FuncDecl>,
}

/// A custom datatype sort.
#[derive(Debug)]
pub struct DatatypeSort {
    pub sort: Sort,
    pub variants: Vec<DatatypeVariant>,
}

/// Parameter set used to configure many components (simplifiers, tactics, solvers, etc).
pub struct Params {
    ctx: Context,
    z3_params: Z3_params,
}

/// Descriptions of the parameters a component (e.g. a [`Solver`]) accepts.
///
/// Use it with [`Params::validate()`] to check a [`Params`] set before applying it.
pub struct ParamDescrs {
    ctx: Context,
    z3_param_descrs: Z3_param_descrs,
}

/// Result of a satisfiability query.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SatResult {
    /// The query is unsatisfiable.
    Unsat,
    /// The query was interrupted, timed out or otherwise failed.
    Unknown,
    /// The query is satisfiable.
    Sat,
}

/// A pattern for quantifier instantiation, used to guide quantifier instantiation.
pub struct Pattern {
    ctx: Context,
    z3_pattern: Z3_pattern,
}

/// Collection of subgoals resulting from applying of a tactic to a goal.
#[derive(Debug)]
pub struct ApplyResult {
    ctx: Context,
    z3_apply_result: Z3_apply_result,
}

/// Basic building block for creating custom solvers for specific problem domains.
///
/// Z3 provides a variety of tactics, which can be queried via
/// [`Tactic::list_all()`]. Individual tactics can be created via
/// [`Tactic::new()`].
///
/// Various combinators are available to combine tactics:
///
/// - [`Tactic::repeat()`]
/// - [`Tactic::try_for()`]
/// - [`Tactic::and_then()`]
/// - [`Tactic::or_else()`]
/// - [`Tactic::probe_or_else()`]
/// - [`Tactic::when()`]
/// - [`Tactic::cond()`]
///
/// Finally, a solver utilizing a tactic can be created via
/// [`Tactic::solver()`].
pub struct Tactic {
    ctx: Context,
    z3_tactic: Z3_tactic,
}

/// Set of formulas that can be solved and/or transformed using tactics and solvers.
pub struct Goal {
    ctx: Context,
    z3_goal: Z3_goal,
}

/// Function/predicate used to inspect a goal and collect information
/// that may be used to decide which solver and/or preprocessing step
/// will be used.
///
/// Z3 provides a variety of probes, which can be queried via
/// [`Probe::list_all()`].
pub struct Probe {
    ctx: Context,
    z3_probe: Z3_probe,
}

/// Statistical data about a solver.
///
/// # See also:
///
/// - [`Optimize::get_statistics()`]
/// - [`Solver::get_statistics()`]
pub struct Statistics {
    ctx: Context,
    z3_stats: Z3_stats,
}

/// Runs the provided callback with all inner Z3 calls using the provided [`Context`].
///
/// The callback runs on a new thread, and this function blocks until that thread terminates.
/// Together with the [`Send`] bounds on the closure and return type, this prevents mixing Z3
/// objects belonging to multiple [`Context`]s. If you need to move Z3 data into or out of the
/// closure, use [`PrepareSynchronized::synchronized()`].
///
/// Since the callback has its own thread, it does not see the caller's `thread_local!` values.
/// To configure Z3 without a separate thread, use [`Context::init_thread_local_from`].
/// The thread has an 8 MiB stack; use [`with_z3_context_on`] to change this.
///
/// Most users should prefer to use [`with_z3_config`] instead; this function is present
/// to allow advanced users to use a [`Context`] they unsafely created themselves.
///
/// Not available on WebAssembly, which can't spawn threads by default.
///
/// # Panics
///
/// Resumes any panic from the callback on the calling thread. Also panics if a thread can't be
/// spawned.
///
/// # See also
///
/// - [`with_z3_config`]
#[cfg(not(target_family = "wasm"))]
pub fn with_z3_context<T: FnOnce() -> R + Send, R: Send>(ctx: &Context, callback: T) -> R {
    with_z3_context_on(default_thread_builder(), ctx, callback)
        .expect("failed to spawn a thread for the Z3 context")
}

/// Like [`with_z3_context`], but runs the callback on a thread created from the given
/// [`thread::Builder`], which can set its stack size and name.
///
/// See [`with_z3_config_on`] for an example.
///
/// Not available on WebAssembly, which can't spawn threads by default.
///
/// # Errors
///
/// Returns an error if the thread can't be spawned. The callback is not run in that case.
///
/// # Panics
///
/// Resumes any panic from the callback on the calling thread.
#[cfg(not(target_family = "wasm"))]
pub fn with_z3_context_on<T: FnOnce() -> R + Send, R: Send>(
    builder: thread::Builder,
    ctx: &Context,
    callback: T,
) -> io::Result<R> {
    ctx.run_isolated(builder, callback)
}

/// Z3 can recurse deeply, so this uses the usual stack size for a main thread instead of Rust's
/// smaller default for spawned threads.
#[cfg(not(target_family = "wasm"))]
fn default_thread_builder() -> thread::Builder {
    thread::Builder::new()
        .name("z3-context".to_owned())
        .stack_size(8 * 1024 * 1024)
}

/// Runs the provided callback with all inner Z3 calls using a [`Context`] derived
/// from the provided [`Config`].
///
/// The callback runs on a new thread, and this function blocks until that thread terminates.
/// Together with the [`Send`] bounds on the closure and return type, this prevents mixing Z3
/// objects belonging to multiple [`Context`]s. If you need to move Z3 data into or out of the
/// closure, use [`PrepareSynchronized::synchronized()`].
///
/// Since the callback has its own thread, it does not see the caller's `thread_local!` values.
/// To configure Z3 without a separate thread, use [`Context::init_thread_local`] or
/// [`Context::init_global_config`].
/// The thread has an 8 MiB stack; use [`with_z3_config_on`] to change this.
///
/// Not available on WebAssembly, which can't spawn threads by default.
///
/// # Panics
///
/// Resumes any panic from the callback on the calling thread. Also panics if a thread can't be
/// spawned.
///
/// # Examples
///
/// ```
///  # use z3::{Config, Solver, with_z3_config};
///  # fn make_my_assertions(s: &Solver) {}
///  let mut cfg = Config::new();
///  // Set a timeout of 5 seconds
///  cfg.set_timeout_msec(5000);
///
///  with_z3_config(&cfg, || {
///     let solver = Solver::new();
///
///     make_my_assertions(&solver);
///
///     // this check will have a five-second timeout
///     solver.check()
///  });
/// ```
///
/// # See also
///
/// - [`with_z3_context`]
#[cfg(not(target_family = "wasm"))]
pub fn with_z3_config<T: FnOnce() -> R + Send, R: Send>(cfg: &Config, callback: T) -> R {
    with_z3_context(&Context::new(cfg), callback)
}

/// Like [`with_z3_config`], but runs the callback on a thread created from the given
/// [`thread::Builder`], which can set its stack size and name.
///
/// The builder is used as is, so if it doesn't set a stack size, the thread gets Rust's default
/// for spawned threads instead of the larger one used by [`with_z3_config`].
///
/// Not available on WebAssembly, which can't spawn threads by default.
///
/// # Errors
///
/// Returns an error if the thread can't be spawned. The callback is not run in that case.
///
/// # Panics
///
/// Resumes any panic from the callback on the calling thread.
///
/// # Examples
///
/// ```
/// use std::thread;
/// use z3::{Config, SatResult, Solver, with_z3_config_on};
///
/// let builder = thread::Builder::new().stack_size(64 * 1024 * 1024);
/// let result = with_z3_config_on(builder, &Config::new(), || Solver::new().check())?;
/// assert_eq!(result, SatResult::Sat);
/// # Ok::<(), std::io::Error>(())
/// ```
#[cfg(not(target_family = "wasm"))]
pub fn with_z3_config_on<T: FnOnce() -> R + Send, R: Send>(
    builder: thread::Builder,
    cfg: &Config,
    callback: T,
) -> io::Result<R> {
    with_z3_context_on(builder, &Context::new(cfg), callback)
}
