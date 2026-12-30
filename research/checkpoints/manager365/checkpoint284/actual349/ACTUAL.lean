import P196.Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
import P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

/-!
SOURCE_ONLY_UNCOMPILED. Additive original-seven-input attachment.
The whole previous result is retained first. The SAME p/P/h/H/growing
witnesses retain their complete previous predicates and correlated ports.
Only the internal paired-prefix3/4/9 case gains the necessary actual
predecessor restriction. It is not a new original caller premise.
-/
namespace Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

set_option autoImplicit false
set_option Elab.async false

def HeadThirteen349Ancestry (tau W : Nat) (g : Nat → Nat) : Prop :=
  ∃ p P h H,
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

def Compatible349EntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧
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
        HeadThirteen349Ancestry (t - 2) W g))

/-- The original tuple is destructured once and returned unchanged. -/
theorem same_head13_oldest_349
    (tau W : Nat) (g : Nat → Nat)
    (ht : 108 ≤ tau) (hOld : HeadThirteenAncestry tau W g) :
    HeadThirteenAncestry tau W g ∧ HeadThirteen349Ancestry tau W g := by
  refine ⟨hOld, ?_⟩
  obtain ⟨p, P, h, H, hp, hh, hPW, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors⟩ := hOld
  refine ⟨p, P, h, H, hp, hh, hPW, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors, ?_⟩
  intro hprefix
  exact actual_349_ancestry (tau - 2) H h (by omega) hh hprefix

/-- All seven original inputs and the complete previous conclusion remain literal.
The new condition is nested inside the old k2/head13/SAME-oldest branch. -/
theorem first_hit_two_source_349
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d := by
  have hOld := first_hit_two_source_compatibility t L d ht hcan hfirst hpal
  refine ⟨hOld, ?_⟩
  rcases hOld.2 with hover | hnongrowth
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, hHead13⟩ := hnongrowth
    refine Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, ?_⟩
    intro hk2 h13
    exact (same_head13_oldest_349 (t - 2) W g (by omega) (hHead13 hk2 h13)).2

#print axioms HeadThirteen349Ancestry
#print axioms Compatible349EntryCases
#print axioms same_head13_oldest_349
#print axioms first_hit_two_source_349

end Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
