import P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

/-! FULL imported source-only audit. All public types and complete predicate bodies. -/
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

set_option autoImplicit false
set_option Elab.async false

example (H P : Nat) (h p g : Nat → Nat) :
    Next349GuardPorts H P h p g ↔
    (P = H ∧ h 3 ≤ 17 ∧ p 3 ≤ 15 ∧ g 3 ≤ 11 ∧
  ((carry g (P - 3) = 0 ∧
      carry (nextColumns g P) (P - 2) = 1 ∧ (g 3 ≤ 4 ∨ g 3 = 9)) ∨
    (carry g (P - 3) = 1 ∧
      carry (nextColumns g P) (P - 2) = 0 ∧ 9 ≤ g 3 ∧ g 3 ≤ 11))) := Iff.rfl

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hOld : Actual349Ancestry tau H d) :
    4 ≤ H ∧ columnSum d H 3 ≤ 17 :=
  actual_349_fourth_bound tau H d ht hOld

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hpr : SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hH4 : 4 ≤ H)
    (hprefix : wordPrefix h 3 = [3,4,9])
    (hmax : h 3 ≤ 17)
    (hsurv : Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2))) :
    Next349GuardPorts H P h p g :=
  next_guard_ports H P h p g growing hpr hH4 hprefix hmax hsurv

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.Next349GuardPorts
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.actual_349_fourth_bound
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.next_guard_ports
