import P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
import P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

/-!
SOURCE_ONLY_UNCOMPILED. The complete previous original-seven-input result
is retained first. No prefix, membership, age or independent carry bit is
added to the caller. The internal3/4/9 branch gains two SAME actual
predecessors at clocks derived from the original t>=110.
Neither original head13 mode is excluded.
-/
namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

set_option autoImplicit false
set_option Elab.async false

def HeadThirteen349FurtherAncestry (tau W : Nat) (g : Nat → Nat) : Prop :=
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
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349FurtherAncestry (tau - 2) H h)

def Compatible349FurtherEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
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
        HeadThirteen349FurtherAncestry (t - 2) W g))

/-- Preserve all old p/P/h/H/growing witnesses and both old conditionals. -/
theorem same_head13_oldest_349_further
    (tau W : Nat) (g : Nat → Nat)
    (ht : 108 ≤ tau) (hOld : HeadThirteen349Ancestry tau W g) :
    HeadThirteen349Ancestry tau W g ∧ HeadThirteen349FurtherAncestry tau W g := by
  refine ⟨hOld, ?_⟩
  obtain ⟨p, P, h, H, hp, hh, hPW, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors, ancestry⟩ := hOld
  refine ⟨p, P, h, H, hp, hh, hPW, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors, ancestry, ?_⟩
  intro hprefix
  exact (same_349_further (tau - 2) H h (by omega) (ancestry hprefix)).2

/-- Literal original7 header and the entire prior conclusion are retained. -/
theorem first_hit_two_source_349_further
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d
    ) ∧ Compatible349FurtherEntryCases t L d := by
  have hOld := first_hit_two_source_349 t L d ht hcan hfirst hpal
  refine ⟨hOld, ?_⟩
  rcases hOld.2 with hover | hnongrowth
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, hHead13⟩ := hnongrowth
    refine Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, ?_⟩
    intro hk2 h13
    exact (same_head13_oldest_349_further (t - 2) W g (by omega)
      (hHead13 hk2 h13)).2

#print axioms HeadThirteen349FurtherAncestry
#print axioms Compatible349FurtherEntryCases
#print axioms same_head13_oldest_349_further
#print axioms first_hit_two_source_349_further

end Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
