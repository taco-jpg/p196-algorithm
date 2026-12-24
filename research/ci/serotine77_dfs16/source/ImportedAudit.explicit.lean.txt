import P196.K1WindowRetention.DFS

/-! SOURCE-ONLY explicit imported-type contract; never executed. -/
namespace P196.K1WindowRetention.DFS.ImportedAudit
set_option autoImplicit false
set_option Elab.async false

-- feasible_eq_of_prefixEq
example
  {E : Program} {assigned H : Nat}
    {left right : Row} (h : PrefixEq assigned left right) :
    feasible E assigned H left = feasible E assigned H right :=
  @P196.K1WindowRetention.DFS.feasible_eq_of_prefixEq E assigned H left right h
#print axioms P196.K1WindowRetention.DFS.feasible_eq_of_prefixEq

-- prefixFits_put
example
  {E : Program} {assigned : Nat} {digits X : Row}
    (hfit : PrefixFits E assigned digits X) (ha : assigned < E.freeWidth) :
    PrefixFits E (assigned + 1) (putDigit digits assigned (X (10 + assigned))) X :=
  @P196.K1WindowRetention.DFS.prefixFits_put E assigned digits X hfit ha
#print axioms P196.K1WindowRetention.DFS.prefixFits_put

-- fitting_choice_allowed
example
  {E : Program} {assigned : Nat} {digits X : Row}
    (hfit : PrefixFits E assigned digits X) (_ha : assigned < E.freeWidth) :
    choiceAllowed E assigned (X (10 + assigned)) :=
  @P196.K1WindowRetention.DFS.fitting_choice_allowed E assigned digits X hfit _ha
#print axioms P196.K1WindowRetention.DFS.fitting_choice_allowed

-- dfsLeaves_eq_of_prefixEq
example
  {E : Program} {H remaining assigned : Nat}
    {left right : Row} (h : PrefixEq assigned left right) :
    dfsLeaves E H remaining assigned left = dfsLeaves E H remaining assigned right :=
  @P196.K1WindowRetention.DFS.dfsLeaves_eq_of_prefixEq E H remaining assigned left right h
#print axioms P196.K1WindowRetention.DFS.dfsLeaves_eq_of_prefixEq

-- dfsLeaves_lower_of_retained
example
  {E : Program} {H remaining assigned : Nat}
    {digits X : Row} (hb : 2 ≤ E.base)
    (hret : ∀ a ds, PrefixFits E a ds X → feasible E a H ds = true)
    (hfit : PrefixFits E assigned digits X)
    (hend : assigned + remaining = E.freeWidth) :
    1 ≤ dfsLeaves E H remaining assigned digits :=
  @P196.K1WindowRetention.DFS.dfsLeaves_lower_of_retained E H remaining assigned digits X hb hret hfit hend
#print axioms P196.K1WindowRetention.DFS.dfsLeaves_lower_of_retained

-- searchLeaves_lower_of_retained
example
  {E : Program} {H assigned : Nat}
    {digits X : Row} (hb : 2 ≤ E.base)
    (hret : ∀ a ds, PrefixFits E a ds X → feasible E a H ds = true)
    (hfit : PrefixFits E assigned digits X) :
    1 ≤ searchLeaves E H assigned digits :=
  @P196.K1WindowRetention.DFS.searchLeaves_lower_of_retained E H assigned digits X hb hret hfit
#print axioms P196.K1WindowRetention.DFS.searchLeaves_lower_of_retained

-- searchLeaves_lower_of_concrete
example
  {E : Program} {assigned H : Nat} {digits : Row} {X : Nat → Row}
    (hH : 1 ≤ H) (hfirst : FrameLegal (frame E 0))
    (hfit : PrefixFits E assigned digits (X 0))
    (hlegal : ∀ k, k < H → FrameLegal (frame E k))
    (hstep : ∀ k, k < H → ConcreteStep (frame E k) (X k) (X (k + 1))) :
    1 ≤ searchLeaves E H assigned digits :=
  @P196.K1WindowRetention.DFS.searchLeaves_lower_of_concrete E assigned H digits X hH hfirst hfit hlegal hstep
#print axioms P196.K1WindowRetention.DFS.searchLeaves_lower_of_concrete

-- dfsLeaves_le_power
example
  (E : Program) (H remaining assigned : Nat) (digits : Row) :
    dfsLeaves E H remaining assigned digits ≤ (2 * E.base - 1) ^ remaining :=
  @P196.K1WindowRetention.DFS.dfsLeaves_le_power E H remaining assigned digits
#print axioms P196.K1WindowRetention.DFS.dfsLeaves_le_power

-- searchLeaves_le_power
example
  (E : Program) (H assigned : Nat) (digits : Row) :
    searchLeaves E H assigned digits ≤ (2 * E.base - 1) ^ (E.freeWidth - assigned) :=
  @P196.K1WindowRetention.DFS.searchLeaves_le_power E H assigned digits
#print axioms P196.K1WindowRetention.DFS.searchLeaves_le_power

-- dfsLeaves64_eq
example
  (E : Program) (H remaining assigned : Nat) (digits : Row) :
    dfsLeaves64 E H remaining assigned digits =
      UInt64.ofNat (dfsLeaves E H remaining assigned digits) :=
  @P196.K1WindowRetention.DFS.dfsLeaves64_eq E H remaining assigned digits
#print axioms P196.K1WindowRetention.DFS.dfsLeaves64_eq

-- searchLeaves64_eq
example
  (E : Program) (H assigned : Nat) (digits : Row) :
    searchLeaves64 E H assigned digits = UInt64.ofNat (searchLeaves E H assigned digits) :=
  @P196.K1WindowRetention.DFS.searchLeaves64_eq E H assigned digits
#print axioms P196.K1WindowRetention.DFS.searchLeaves64_eq

-- searchLeaves64_toNat
example
  (E : Program) (H assigned : Nat) (digits : Row) :
    (searchLeaves64 E H assigned digits).toNat =
      searchLeaves E H assigned digits % UInt64.size :=
  @P196.K1WindowRetention.DFS.searchLeaves64_toNat E H assigned digits
#print axioms P196.K1WindowRetention.DFS.searchLeaves64_toNat

-- searchLeaves64_zero_iff_of_bound
example
  {E : Program} {H assigned : Nat} {digits : Row}
    (hbound : searchLeaves E H assigned digits < UInt64.size) :
    (searchLeaves64 E H assigned digits).toNat = 0 ↔ searchLeaves E H assigned digits = 0 :=
  @P196.K1WindowRetention.DFS.searchLeaves64_zero_iff_of_bound E H assigned digits hbound
#print axioms P196.K1WindowRetention.DFS.searchLeaves64_zero_iff_of_bound

-- searchLeaves_no_wrap_of_power_bound
example
  {E : Program} {H assigned : Nat} {digits : Row}
    (hpower : (2 * E.base - 1) ^ (E.freeWidth - assigned) < UInt64.size) :
    searchLeaves E H assigned digits < UInt64.size :=
  @P196.K1WindowRetention.DFS.searchLeaves_no_wrap_of_power_bound E H assigned digits hpower
#print axioms P196.K1WindowRetention.DFS.searchLeaves_no_wrap_of_power_bound

-- searchLeaves64_ne_zero_of_concrete
example
  {E : Program} {assigned H : Nat} {digits : Row} {X : Nat → Row}
    (hH : 1 ≤ H) (hfirst : FrameLegal (frame E 0))
    (hfit : PrefixFits E assigned digits (X 0))
    (hlegal : ∀ k, k < H → FrameLegal (frame E k))
    (hstep : ∀ k, k < H → ConcreteStep (frame E k) (X k) (X (k + 1)))
    (hbound : searchLeaves E H assigned digits < UInt64.size) :
    (searchLeaves64 E H assigned digits).toNat ≠ 0 :=
  @P196.K1WindowRetention.DFS.searchLeaves64_ne_zero_of_concrete E assigned H digits X hH hfirst hfit hlegal hstep hbound
#print axioms P196.K1WindowRetention.DFS.searchLeaves64_ne_zero_of_concrete

-- zero_report_excludes_concrete
example
  {E : Program} {assigned H : Nat} {digits : Row}
    (hH : 1 ≤ H) (hfirst : FrameLegal (frame E 0))
    (hlegal : ∀ k, k < H → FrameLegal (frame E k))
    (hbound : searchLeaves E H assigned digits < UInt64.size)
    (hzero : (searchLeaves64 E H assigned digits).toNat = 0) :
    ¬ ∃ X : Nat → Row, PrefixFits E assigned digits (X 0) ∧
      ∀ k, k < H → ConcreteStep (frame E k) (X k) (X (k + 1)) :=
  @P196.K1WindowRetention.DFS.zero_report_excludes_concrete E assigned H digits hH hfirst hlegal hbound hzero
#print axioms P196.K1WindowRetention.DFS.zero_report_excludes_concrete

end P196.K1WindowRetention.DFS.ImportedAudit
