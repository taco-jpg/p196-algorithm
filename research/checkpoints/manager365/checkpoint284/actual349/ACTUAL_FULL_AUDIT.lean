import P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility

set_option autoImplicit false
set_option Elab.async false

/- Full4/18 imported audit. Every definition binds its complete predicate body. -/

example (tau W : Nat) (g : Nat → Nat) :
    HeadThirteen349Ancestry tau W g ↔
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
          Actual349Ancestry (tau - 2) H h)) := Iff.rfl

example (t L : Nat) (d : Nat → Nat) :
    Compatible349EntryCases t L d ↔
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
        HeadThirteen349Ancestry (t - 2) W g))) := Iff.rfl

example
    (tau W : Nat) (g : Nat → Nat)
    (ht : 108 ≤ tau) (hOld : HeadThirteenAncestry tau W g) :
    HeadThirteenAncestry tau W g ∧ HeadThirteen349Ancestry tau W g := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.same_head13_oldest_349 tau W g ht hOld

example
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.first_hit_two_source_349 t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.HeadThirteen349Ancestry
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.Compatible349EntryCases
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.same_head13_oldest_349
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.first_hit_two_source_349
