use std::convert::TryInto;
use std::ffi::CStr;
use std::fmt;
use std::ptr::NonNull;
use z3_sys::*;

use crate::{Context, Error, FuncDecl, Sort, SortDiffers, Symbol};

impl Sort {
    pub(crate) unsafe fn wrap(ctx: &Context, z3_sort: Z3_sort) -> Sort {
        unsafe {
            Z3_inc_ref(
                ctx.z3_ctx.as_ptr(),
                Z3_sort_to_ast(ctx.z3_ctx.as_ptr(), z3_sort).unwrap(),
            );
        }
        Sort {
            ctx: ctx.clone(),
            z3_sort,
        }
    }

    pub fn get_z3_sort(&self) -> Z3_sort {
        self.z3_sort
    }

    pub fn uninterpreted(name: Symbol) -> Sort {
        let ctx = &Context::thread_local();

        unsafe {
            Self::wrap(
                ctx,
                Z3_mk_uninterpreted_sort(ctx.z3_ctx.as_ptr(), name.as_z3_symbol()).unwrap(),
            )
        }
    }

    pub fn bool() -> Sort {
        unsafe {
            let ctx = &Context::thread_local();
            Self::wrap(ctx, Z3_mk_bool_sort(ctx.z3_ctx.as_ptr()).unwrap())
        }
    }

    pub fn int() -> Sort {
        unsafe {
            let ctx = &Context::thread_local();
            Self::wrap(ctx, Z3_mk_int_sort(ctx.z3_ctx.as_ptr()).unwrap())
        }
    }

    pub fn real() -> Sort {
        unsafe {
            let ctx = &Context::thread_local();
            Self::wrap(ctx, Z3_mk_real_sort(ctx.z3_ctx.as_ptr()).unwrap())
        }
    }

    /// Create the Complex sort. Complex numbers are pairs of Reals.
    #[cfg(z3_5_3_2)]
    pub fn complex() -> Sort {
        unsafe {
            let ctx = &Context::thread_local();
            Self::wrap(ctx, Z3_mk_complex_sort(ctx.z3_ctx.as_ptr()).unwrap())
        }
    }

    pub fn float(ebits: u32, sbits: u32) -> Sort {
        unsafe {
            let ctx = &Context::thread_local();
            Self::wrap(
                ctx,
                Z3_mk_fpa_sort(ctx.z3_ctx.as_ptr(), ebits, sbits).unwrap(),
            )
        }
    }

    pub fn float32() -> Sort {
        unsafe {
            let ctx = &Context::thread_local();
            Self::wrap(ctx, Z3_mk_fpa_sort(ctx.z3_ctx.as_ptr(), 8, 24).unwrap())
        }
    }

    pub fn double() -> Sort {
        unsafe {
            let ctx = &Context::thread_local();
            Self::wrap(ctx, Z3_mk_fpa_sort(ctx.z3_ctx.as_ptr(), 11, 53).unwrap())
        }
    }

    pub fn string() -> Sort {
        unsafe {
            let ctx = &Context::thread_local();
            Self::wrap(ctx, Z3_mk_string_sort(ctx.z3_ctx.as_ptr()).unwrap())
        }
    }

    pub fn char() -> Sort {
        unsafe {
            let ctx = &Context::thread_local();
            Self::wrap(ctx, Z3_mk_char_sort(ctx.z3_ctx.as_ptr()).unwrap())
        }
    }

    pub fn bitvector(sz: u32) -> Sort {
        let ctx = &Context::thread_local();

        unsafe {
            Self::wrap(
                ctx,
                Z3_mk_bv_sort(ctx.z3_ctx.as_ptr(), sz as ::std::os::raw::c_uint).unwrap(),
            )
        }
    }

    pub fn array(domain: &Sort, range: &Sort) -> Sort {
        let ctx = &Context::thread_local();

        unsafe {
            Self::wrap(
                ctx,
                Z3_mk_array_sort(ctx.z3_ctx.as_ptr(), domain.z3_sort, range.z3_sort).unwrap(),
            )
        }
    }

    pub fn set(elt: &Sort) -> Sort {
        let ctx = &Context::thread_local();

        unsafe {
            Self::wrap(
                ctx,
                Z3_mk_set_sort(ctx.z3_ctx.as_ptr(), elt.z3_sort).unwrap(),
            )
        }
    }

    pub fn seq(elt: &Sort) -> Sort {
        let ctx = &Context::thread_local();

        unsafe {
            Self::wrap(
                ctx,
                Z3_mk_seq_sort(ctx.z3_ctx.as_ptr(), elt.z3_sort).unwrap(),
            )
        }
    }

    /// Create a finite set sort with the given element sort.
    ///
    /// Z3 has no dedicated [`SortKind`] for finite sets, so [`Sort::kind`]
    /// returns [`SortKind::Unknown`] for the resulting sort. Use
    /// [`Sort::is_finite_set`] to recognize it.
    // Requires Z3 >= 5.0.0 (auto-detected; see z3/build.rs).
    #[cfg(z3_5_0_0)]
    pub fn finite_set(elt: &Sort) -> Sort {
        let ctx = &Context::thread_local();

        unsafe {
            Self::wrap(
                ctx,
                Z3_mk_finite_set_sort(ctx.z3_ctx.as_ptr(), elt.z3_sort).unwrap(),
            )
        }
    }

    /// Create an enumeration sort.
    ///
    /// Creates a Z3 enumeration sort with the given `name`.
    /// The enum variants will have the names in `enum_names`.
    /// Three things are returned:
    /// - the created `Sort`,
    /// - constants to create the variants,
    /// - and testers to check if a value is equal to a variant.
    ///
    /// Calling this again with the same `name` and `enum_names` returns the existing sort.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Z3`] if `name` is already declared as a different datatype.
    ///
    /// # Examples
    /// ```
    /// # use z3::{Config, Context, SatResult, Solver, Sort, Symbol};
    /// # let cfg = Config::new();
    /// # let solver = Solver::new();
    /// let (colors, color_consts, color_testers) = Sort::enumeration(
    ///     "Color".into(),
    ///     &[
    ///         "Red".into(),
    ///         "Green".into(),
    ///         "Blue".into(),
    ///     ],
    /// )?;
    ///
    /// let red_const = color_consts[0].apply(&[]);
    /// let red_tester = &color_testers[0];
    /// let eq = red_tester.apply(&[&red_const]);
    ///
    /// assert_eq!(solver.check(), SatResult::Sat);
    /// let model = solver.get_model().unwrap();;
    ///
    /// assert!(model.eval(&eq, true).unwrap().as_bool().unwrap().as_bool().unwrap());
    /// # Ok::<(), z3::Error>(())
    /// ```
    pub fn enumeration(
        name: Symbol,
        enum_names: &[Symbol],
    ) -> Result<(Sort, Vec<FuncDecl>, Vec<FuncDecl>), Error> {
        let ctx = &Context::thread_local();
        let name = name.as_z3_symbol();
        let enum_names: Vec<_> = enum_names.iter().map(|s| s.as_z3_symbol()).collect();
        let mut enum_consts = vec![std::ptr::null_mut::<_Z3_func_decl>(); enum_names.len()];
        let mut enum_testers = vec![std::ptr::null_mut::<_Z3_func_decl>(); enum_names.len()];

        let created = ctx.checked(|c| unsafe {
            Z3_mk_enumeration_sort(
                c,
                name,
                enum_names.len().try_into().unwrap(),
                enum_names.as_ptr(),
                enum_consts.as_mut_ptr() as *mut Z3_func_decl,
                enum_testers.as_mut_ptr() as *mut Z3_func_decl,
            )
        });
        let sort = match created {
            Ok(sort) => sort,
            // Z3 refuses to redeclare a datatype name. If the existing declaration is the
            // same enumeration, hand it back so that repeated calls are harmless.
            Err(err @ Error::Z3 { .. }) => {
                return Self::existing_enumeration(ctx, name, &enum_names).ok_or(err);
            }
            Err(err) => return Err(err),
        };

        // `wrap` takes a reference on each handle.
        let sort = unsafe { Self::wrap(ctx, sort) };
        let wrap_decls = |decls: Vec<*mut _Z3_func_decl>| {
            decls
                .into_iter()
                .map(|d| unsafe { FuncDecl::wrap(ctx, NonNull::new(d).unwrap()) })
                .collect::<Vec<_>>()
        };
        Ok((sort, wrap_decls(enum_consts), wrap_decls(enum_testers)))
    }

    /// Looks up the datatype already declared as `name`, and returns it with its constants and
    /// testers if it is an enumeration with exactly the variants `enum_names`, in order.
    fn existing_enumeration(
        ctx: &Context,
        name: Z3_symbol,
        enum_names: &[Z3_symbol],
    ) -> Option<(Sort, Vec<FuncDecl>, Vec<FuncDecl>)> {
        let sort = ctx
            .checked(|c| unsafe { Z3_mk_datatype_sort(c, name, 0, std::ptr::null()) })
            .ok()?;
        let sort = unsafe { Self::wrap(ctx, sort) };
        let s = sort.z3_sort;
        let n = ctx
            .checked(|c| unsafe { Z3_get_datatype_sort_num_constructors(c, s) })
            .ok()?;
        if n as usize != enum_names.len() {
            return None;
        }
        let mut consts = Vec::with_capacity(enum_names.len());
        let mut testers = Vec::with_capacity(enum_names.len());
        for (i, &expected) in (0..n).zip(enum_names) {
            let cons = ctx
                .checked(|c| unsafe { Z3_get_datatype_sort_constructor(c, s, i) })
                .ok()?;
            let cons = unsafe { FuncDecl::wrap(ctx, cons) };
            let cons_name = ctx
                .checked(|c| unsafe { Z3_get_decl_name(c, cons.z3_func_decl) })
                .ok()?;
            // Symbols are interned, so equal names are equal handles.
            if cons_name != expected || cons.arity() != 0 {
                return None;
            }
            let tester = ctx
                .checked(|c| unsafe { Z3_get_datatype_sort_recognizer(c, s, i) })
                .ok()?;
            consts.push(cons);
            testers.push(unsafe { FuncDecl::wrap(ctx, tester) });
        }
        Some((sort, consts, testers))
    }

    pub fn kind(&self) -> SortKind {
        unsafe { Z3_get_sort_kind(self.ctx.z3_ctx.as_ptr(), self.z3_sort) }
    }

    /// Returns `Some(e)` where `e` is the number of exponent bits if the sort
    /// is a `FloatingPoint` and `None` otherwise.
    pub fn float_exponent_size(&self) -> Option<u32> {
        if self.kind() == SortKind::FloatingPoint {
            Some(unsafe { Z3_fpa_get_ebits(self.ctx.z3_ctx.as_ptr(), self.z3_sort) })
        } else {
            None
        }
    }

    /// Returns `Some(s)` where `s` is the number of significand bits if the sort
    /// is a `FloatingPoint` and `None` otherwise.
    pub fn float_significand_size(&self) -> Option<u32> {
        if self.kind() == SortKind::FloatingPoint {
            Some(unsafe { Z3_fpa_get_sbits(self.ctx.z3_ctx.as_ptr(), self.z3_sort) })
        } else {
            None
        }
    }

    /// Return if this Sort is for an `Array` or a `Set`.
    ///
    /// # Examples
    /// ```
    /// # use z3::{Config, Context, Sort, ast::Ast, ast::Int, ast::Bool};
    /// let bool_sort = Sort::bool();
    /// let int_sort = Sort::int();
    /// let array_sort = Sort::array(&int_sort, &bool_sort);
    /// let set_sort = Sort::set(&int_sort);
    /// assert!(array_sort.is_array());
    /// assert!(set_sort.is_array());
    /// assert!(!int_sort.is_array());
    /// assert!(!bool_sort.is_array());
    /// ```
    pub fn is_array(&self) -> bool {
        self.kind() == SortKind::Array
    }

    /// Return the `Sort` of the domain for `Array`s of this `Sort`.
    ///
    /// If this `Sort` is an `Array` or `Set`, it has a domain sort, so return it.
    /// If this is not an `Array` or `Set` `Sort`, return `None`.
    /// # Examples
    /// ```
    /// # use z3::{Config, Context, Sort, ast::Ast, ast::Int, ast::Bool};
    /// let bool_sort = Sort::bool();
    /// let int_sort = Sort::int();
    /// let array_sort = Sort::array(&int_sort, &bool_sort);
    /// let set_sort = Sort::set(&int_sort);
    /// assert_eq!(array_sort.array_domain().unwrap(), int_sort);
    /// assert_eq!(set_sort.array_domain().unwrap(), int_sort);
    /// assert!(int_sort.array_domain().is_none());
    /// assert!(bool_sort.array_domain().is_none());
    /// ```
    pub fn array_domain(&self) -> Option<Sort> {
        if self.is_array() {
            unsafe {
                let domain_sort = Z3_get_array_sort_domain(self.ctx.z3_ctx.as_ptr(), self.z3_sort)?;
                Some(Self::wrap(&self.ctx, domain_sort))
            }
        } else {
            None
        }
    }

    /// Return the `Sort` of the range for `Array`s of this `Sort`.
    ///
    /// If this `Sort` is an `Array` it has a range sort, so return it.
    /// If this `Sort` is a `Set`, it has an implied range sort of `Bool`.
    /// If this is not an `Array` or `Set` `Sort`, return `None`.
    /// # Examples
    /// ```
    /// # use z3::{Config, Context, Sort, ast::Ast, ast::Int, ast::Bool};
    /// let bool_sort = Sort::bool();
    /// let int_sort = Sort::int();
    /// let array_sort = Sort::array(&int_sort, &bool_sort);
    /// let set_sort = Sort::set(&int_sort);
    /// assert_eq!(array_sort.array_range().unwrap(), bool_sort);
    /// assert_eq!(set_sort.array_range().unwrap(), bool_sort);
    /// assert!(int_sort.array_range().is_none());
    /// assert!(bool_sort.array_range().is_none());
    /// ```
    pub fn array_range(&self) -> Option<Sort> {
        if self.is_array() {
            unsafe {
                let range_sort = Z3_get_array_sort_range(self.ctx.z3_ctx.as_ptr(), self.z3_sort)?;
                Some(Self::wrap(&self.ctx, range_sort))
            }
        } else {
            None
        }
    }

    /// Return `true` if this `Sort` is a `FiniteSet`.
    ///
    /// Note that [`Sort::kind`] returns [`SortKind::Unknown`] for finite set
    /// sorts, so this is the way to identify them.
    ///
    /// # Examples
    /// ```
    /// # use z3::Sort;
    /// let int_sort = Sort::int();
    /// let finite_set_sort = Sort::finite_set(&int_sort);
    /// assert!(finite_set_sort.is_finite_set());
    /// assert!(!int_sort.is_finite_set());
    /// ```
    #[cfg(z3_5_0_0)]
    pub fn is_finite_set(&self) -> bool {
        unsafe { Z3_is_finite_set_sort(self.ctx.z3_ctx.as_ptr(), self.z3_sort) }
    }

    /// Return the element `Sort` of this `FiniteSet` `Sort`.
    ///
    /// Returns `None` if this `Sort` is not a `FiniteSet`.
    /// # Examples
    /// ```
    /// # use z3::Sort;
    /// let int_sort = Sort::int();
    /// let finite_set_sort = Sort::finite_set(&int_sort);
    /// assert_eq!(finite_set_sort.finite_set_basis().unwrap(), int_sort);
    /// assert!(int_sort.finite_set_basis().is_none());
    /// ```
    #[cfg(z3_5_0_0)]
    pub fn finite_set_basis(&self) -> Option<Sort> {
        if self.is_finite_set() {
            unsafe {
                let basis_sort =
                    Z3_get_finite_set_sort_basis(self.ctx.z3_ctx.as_ptr(), self.z3_sort)?;
                Some(Self::wrap(&self.ctx, basis_sort))
            }
        } else {
            None
        }
    }
}

impl Clone for Sort {
    fn clone(&self) -> Self {
        unsafe { Self::wrap(&self.ctx, self.z3_sort) }
    }
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter) -> Result<(), fmt::Error> {
        let p = unsafe { Z3_sort_to_string(self.ctx.z3_ctx.as_ptr(), self.z3_sort) };
        if p.is_null() {
            return Result::Err(fmt::Error);
        }
        match unsafe { CStr::from_ptr(p) }.to_str() {
            Ok(s) => write!(f, "{s}"),
            Err(_) => Result::Err(fmt::Error),
        }
    }
}

impl fmt::Debug for Sort {
    fn fmt(&self, f: &mut fmt::Formatter) -> Result<(), fmt::Error> {
        <Self as fmt::Display>::fmt(self, f)
    }
}

impl PartialEq<Sort> for Sort {
    fn eq(&self, other: &Sort) -> bool {
        unsafe { Z3_is_eq_sort(self.ctx.z3_ctx.as_ptr(), self.z3_sort, other.z3_sort) }
    }
}

impl Eq for Sort {}

impl Drop for Sort {
    fn drop(&mut self) {
        unsafe {
            Z3_dec_ref(
                self.ctx.z3_ctx.as_ptr(),
                Z3_sort_to_ast(self.ctx.z3_ctx.as_ptr(), self.z3_sort).unwrap(),
            );
        }
    }
}

impl SortDiffers {
    pub fn new(left: Sort, right: Sort) -> Self {
        Self { left, right }
    }

    pub fn left(&self) -> &Sort {
        &self.left
    }

    pub fn right(&self) -> &Sort {
        &self.right
    }
}

impl fmt::Display for SortDiffers {
    fn fmt(&self, f: &mut fmt::Formatter) -> Result<(), fmt::Error> {
        write!(
            f,
            "Can not compare nodes, Sort does not match.  Nodes contain types {} and {}",
            self.left, self.right
        )
    }
}
