import P196.Direct196Overflow.ForwardPrefix

/-!
# Reuse of two exclusions in the accepted late three-column invariant

This module reuses the unchanged accepted ForwardPrefix.late_prefix_mem.
The two absent keys were already absent in the accepted 4,194-key FwdW3 tree.
There is no new late-exclusion credit, no early-time claim, and no replay of
the accepted closure or initial-membership certificate.

The retained palindrome-entry membership theorem is a fact about the
overapproximating tree. It does not assert actual occurrence of either entry.
-/

namespace Direct196Overflow.BFwdW3LateTwelveThirteenReuse

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem twelve_thirteen_absent :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (wordCode [12,13,3]) = none ∧
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (wordCode [12,13,12]) = none := by
  constructor <;> decide +kernel

/-- REUSE: both branches are already absent from the accepted late invariant.
The actual canonical row is retained, with only the explicit time-100 guard. -/
theorem actual_late_twelve_thirteen_three_family_impossible
    (t L j : Nat) (d : Nat → Nat)
    (hj : j < 2)
    (hcan : Canonical (orbit 196 t) d L)
    (ht : 100 ≤ t)
    (hhead : wordPrefix (columnSum d L) 3 = [12,13,3+9*j]) : False := by
  have hm :=
    (_root_.Direct196Overflow.ForwardPrefix.late_prefix_mem t L d hcan ht).2
  unfold Agent124.Forward.Mem at hm
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · change wordPrefix (columnSum d L) 3 = [12,13,3] at hhead
    rw [hhead, twelve_thirteen_absent.1] at hm
    exact Bool.false_ne_true hm
  · change wordPrefix (columnSum d L) 3 = [12,13,12] at hhead
    rw [hhead, twelve_thirteen_absent.2] at hm
    exact Bool.false_ne_true hm

/-- Both palindrome entrances remain members of the original abstraction.
Membership is not an actual-orbit occurrence claim. -/
theorem retained_palindrome_entry_membership :
    Agent124.Forward.Mem Agent124.FwdW3.fset [11,0,11] ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset [11,11,0] := by
  constructor <;> decide +kernel

#print axioms actual_late_twelve_thirteen_three_family_impossible
#print axioms retained_palindrome_entry_membership

end Direct196Overflow.BFwdW3LateTwelveThirteenReuse
