import P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeen

/-!
UNCOMPILED IMPORTED AUDIT. Native acceptance remains pending.

The expected type expands the entire physical output condition and both
correlated predecessor alternatives. No branch, carry, or width is hidden
behind a newly introduced predicate.
-/

namespace P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenAudit

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeen.next_nine_nine_zero_seventeen_iff :
  ∀ (r : Nat → Nat) (L : Nat) (_ha : Admissible L r),
    (4 ≤ nextWidth r L ∧
      nextColumns r L 0 = 9 ∧ nextColumns r L 1 = 9 ∧
      nextColumns r L 2 = 0 ∧ nextColumns r L 3 = 17) ↔
    (carry r L = 0 ∧ r 0 = 4 ∧ carry r (L - 2) = 1 ∧
      ((8 ≤ L ∧ r 1 = 9 ∧ r 2 = 10 ∧ r 3 = 8 ∧
          carry r (L - 3) = 0 ∧ carry r (L - 4) = 0) ∨
       (9 ≤ L ∧ r 1 = 14 ∧ r 2 = 9 ∧ r 3 = 18 ∧
          carry r (L - 3) = 1 ∧ carry r (L - 4) = 0))))

#print axioms P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeen.next_nine_nine_zero_seventeen_iff

end P196.Actual196NongrowthAdjacency.IncomingNineNineZeroSeventeenAudit
