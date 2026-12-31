import P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
import P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual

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


/-! FULL imported source-only audit. All public types and complete predicate bodies. -/
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual

set_option autoImplicit false
set_option Elab.async false

example (tau W : Nat) (g : Nat → Nat) :
    HeadThirteen349GuardAncestry tau W g ↔
    (∃ p P h H,
      Canonical (orbit 196 (tau - 1)) p P ∧
      Canonical (orbit 196 (tau - 2)) h H ∧
      P = W ∧ carry (columnSum p P) P = 0 ∧
      columnSum p P 0 = 6 ∧ carry (columnSum p P) (P - 1) = 1 ∧
      SameIncomingDigits h p H P ∧ SameIncomingDigits p g P W ∧
      ((H = P ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (P - 1) = 3) ∨
    (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1))
      ∧ 100 ≤ tau - 2 ∧ 3 ≤ H ∧
      ∃ growing : Bool,
        SameGuardProjection H P (columnSum h H) (columnSum p P) (columnSum g W)
          growing (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        Survives growing (columnSum h H 1) (columnSum h H 2)
          (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349Ancestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349FurtherAncestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349GuardPorts H P (columnSum h H) (columnSum p P) (columnSum g W))) := Iff.rfl

example (t L : Nat) (d : Nat → Nat) :
    Compatible349GuardEntryCases t L d ↔
    ((carry (columnSum d L) L = 1 ∧
    (FirstHitReduction.NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  (carry (columnSum d L) L = 0 ∧
    (∀ i, i < L → columnSum d L i ≤ 9) ∧
    ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
      1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
      carry (columnSum g W) W = 1 ∧
      (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
      IncomingEntryProfiledRun t L k W d e g ∧
      (k = 2 → TwoSourceResidual L W e g) ∧
      (k = 2 → columnSum g W 0 = 13 →
        HeadThirteen349GuardAncestry (t - 2) W g))) := Iff.rfl

example
    (tau W : Nat) (g : Nat → Nat)
    (ht : 108 ≤ tau) (hOld : HeadThirteen349FurtherAncestry tau W g) :
    HeadThirteen349FurtherAncestry tau W g ∧ HeadThirteen349GuardAncestry tau W g :=
  same_head13_guard_column tau W g ht hOld

example
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (
    (
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d
    ) ∧ Compatible349FurtherEntryCases t L d
    ) ∧ Compatible349GuardEntryCases t L d :=
  first_hit_two_source_next_guard t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual.HeadThirteen349GuardAncestry
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual.Compatible349GuardEntryCases
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual.same_head13_guard_column
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual.first_hit_two_source_next_guard
