import P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate
import P196.NeutralNineBoundaryClock.NineteenLiteral.Actual

/-! Unconditional physical consumers of the exact original finite certificate.
No odd carry-clock premise, independent target, or shortened physical period
is introduced. All cap rows remain indexed modulo 228. -/
namespace NeutralNineBoundaryClock.NineteenLiteral

open NeutralNineLeftCharge NeutralNineTailBudget
open NeutralNineBoundaryClock.PredecessorTrace

set_option autoImplicit false
set_option Elab.async false

/-- An actual complete LEFT20 cap has no literal nineteen-nine row. -/
theorem no_literal_row (P : Nat → List Nat)
    (hw : ∀ t, t < 228 → (P t).length = 20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t < 228) (x : Nat) :
    P t ≠ x :: List.replicate 19 9 :=
  no_literal_row_of_empty survivors_eq_nil P hw hL t ht x

/-- The original complete physical cycle has at most eighteen tail nines. -/
theorem tail_at_most_eighteen (P : Nat → List Nat)
    (hw : ∀ t, t < 228 → (P t).length = 20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t < 228) : tailNines (P t) ≤ 18 :=
  tail_at_most_eighteen_of_empty survivors_eq_nil P hw hL t ht

/-- The SAME supplied realized predecessor never has the none constructor. -/
theorem predecessor_ne_none (P : Nat → List Nat)
    (hw : ∀ t, t < 228 → (P t).length = 20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t < 228) (s : BoundaryState) (p : PredecessorState)
    (hgood : GoodPredecessor t s p) (hreal : RealizesBoundary P t s) :
    p.previous ≠ none :=
  predecessor_ne_none_of_empty survivors_eq_nil P hw hL t ht s p hgood hreal

#print axioms no_literal_row
#print axioms tail_at_most_eighteen
#print axioms predecessor_ne_none

end NeutralNineBoundaryClock.NineteenLiteral
