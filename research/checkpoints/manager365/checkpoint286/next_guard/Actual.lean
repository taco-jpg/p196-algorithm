import P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
import P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

/-!
SOURCE_ONLY_UNCOMPILED. The complete previous original7 result and every
SAME history witness remain first. The3/4/9 conditional gains an actual
next-column guard consequence, not a new caller premise.
Both remaining reflected-port cases and both original head13 modes remain.
-/
namespace Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

set_option autoImplicit false
set_option Elab.async false

def HeadThirteen349GuardAncestry (tau W : Nat) (g : Nat → Nat) : Prop :=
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
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349GuardPorts H P (columnSum h H) (columnSum p P) (columnSum g W))

def Compatible349GuardEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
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
        HeadThirteen349GuardAncestry (t - 2) W g))

/-- The old conditional supplies the earlier canonical history. Its age
and the fourth-column room are derived without changing original inputs. -/
theorem same_head13_guard_column
    (tau W : Nat) (g : Nat → Nat)
    (ht : 108 ≤ tau) (hOld : HeadThirteen349FurtherAncestry tau W g) :
    HeadThirteen349FurtherAncestry tau W g ∧ HeadThirteen349GuardAncestry tau W g := by
  refine ⟨hOld, ?_⟩
  obtain ⟨p, P, h, H, hp, hh, hPW, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors, ancestry, further⟩ := hOld
  refine ⟨p, P, h, H, hp, hh, hPW, hc, h6, hb, hHP, hPG,
    modes, age, room, growing, projection, survivors, ancestry, further, ?_⟩
  intro hprefix
  have bounds := actual_349_fourth_bound (tau - 2) H h (by omega) (ancestry hprefix)
  have pr : SameGuardProjection H P (columnSum h H) (columnSum p P) (columnSum g W)
      growing (carry (columnSum h H) (H - 3)) (carry (columnSum p P) (P - 3))
      (carry (columnSum g W) (P - 3))
      (carry (nextColumns (columnSum g W) P) (P - 2)) := by
    simpa only [hPW] using projection
  have sr : Survives growing (columnSum h H 1) (columnSum h H 2)
      (carry (columnSum h H) (H - 3)) (carry (columnSum p P) (P - 3))
      (carry (columnSum g W) (P - 3))
      (carry (nextColumns (columnSum g W) P) (P - 2)) := by
    simpa only [hPW] using survivors
  exact next_guard_ports H P (columnSum h H) (columnSum p P) (columnSum g W)
    growing pr bounds.1 hprefix bounds.2 sr

/-- The complete previous result is literal as the first new conjunct. -/
theorem first_hit_two_source_next_guard
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (
    (
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d
    ) ∧ Compatible349FurtherEntryCases t L d
    ) ∧ Compatible349GuardEntryCases t L d := by
  have hOld := first_hit_two_source_349_further t L d ht hcan hfirst hpal
  refine ⟨hOld, ?_⟩
  rcases hOld.2 with hover | hnongrowth
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, hHead13⟩ := hnongrowth
    refine Or.inr ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater,
      hentry, hresidual, ?_⟩
    intro hk2 h13
    exact (same_head13_guard_column (t - 2) W g (by omega) (hHead13 hk2 h13)).2

#print axioms HeadThirteen349GuardAncestry
#print axioms Compatible349GuardEntryCases
#print axioms same_head13_guard_column
#print axioms first_hit_two_source_next_guard

end Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual
