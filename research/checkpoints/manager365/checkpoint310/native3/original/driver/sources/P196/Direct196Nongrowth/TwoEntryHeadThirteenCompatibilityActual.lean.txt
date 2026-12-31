import P196.Direct196Nongrowth.TwoEntryActualPrefixResidual
import P196.Direct196Nongrowth.TwoEntryTwoAncestorBoundary
import P196.Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

/-!
SOURCE_ONLY_UNCOMPILED. Exact original-seven-input attachment of the
frozen SAME two-predecessor necessary relation and original FwdW3 restriction.
The complete previous result is returned first. Every old overflowing
alternative and every old k=1..4 nongrowing witness remains present.
Head13 is an implication inside the existing k=2 branch, never an added
caller premise. No head or predecessor mode is excluded.

The oldest canonical clock is (t-2)-2=t-4>=106. The original FwdW3
initialization at100 therefore applies to that SAME oldest row.
The two later zero carries are derived from the old universal hlater
fact using the computed canonical successors of the SAME guarded source.
No new tuple, carry, width, low-word hypothesis or resource allowance is supplied.
-/
namespace Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

set_option autoImplicit false
set_option Elab.async false

def HeadThirteenAncestry (tau W : Nat) (g : Nat → Nat) : Prop :=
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
          (carry (nextColumns (columnSum g W) W) (W - 2))

def CompatibleEntryCases (t L : Nat) (d : Nat → Nat) : Prop :=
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
        HeadThirteenAncestry (t - 2) W g))

/-- The universal old hlater fact is applied to the two computed
canonical successors of the SAME supplied g. No old witness is replaced. -/
private theorem later_zero_carries
    (t W : Nat) (g : Nat → Nat)
    (ht : 2 ≤ t)
    (hg : Canonical (orbit 196 (t - 2)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 2 < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) :
    carry (nextColumns (columnSum g W) W) (W + 1) = 0 ∧
    carry (nextColumns (nextColumns (columnSum g W) W) (W + 1))
      (W + 1) = 0 := by
  let q := columnSum g W
  let rd := extended q W
  let r := columnSum rd (W + 1)
  have hq : carry q W = 1 := hgrow
  have htime1 : t - 2 + 1 = t - 1 := by omega
  have hstep1 : step (orbit 196 (t - 2)) = orbit 196 (t - 1) := by
    change orbit 196 (t - 2 + 1) = orbit 196 (t - 1)
    rw [htime1]
  have hrCan : Canonical (orbit 196 (t - 1)) rd (W + 1) := by
    have h := canonical_next_overflow (orbit 196 (t - 2)) g W hg hgrow
    rw [hstep1] at h
    exact h
  have hr0 : carry r (W + 1) = 0 :=
    hlater (t - 1) (by omega) (by omega) rd (W + 1) hrCan
  have hrow : nextColumns q W = r := by
    funext i
    simp only [nextColumns, hq, Nat.one_ne_zero, if_false, r, rd]
  have htime2 : t - 1 + 1 = t := by omega
  have hstep2 : step (orbit 196 (t - 1)) = orbit 196 t := by
    change orbit 196 (t - 1 + 1) = orbit 196 t
    rw [htime2]
  have hsCan : Canonical (orbit 196 t) (output r) (W + 1) := by
    have h := canonical_next_no_overflow
      (orbit 196 (t - 1)) rd (W + 1) hrCan hr0
    rw [hstep2] at h
    exact h
  have hs0 : carry (columnSum (output r) (W + 1)) (W + 1) = 0 :=
    hlater t (by omega) (Nat.le_refl t) (output r) (W + 1) hsCan
  have hnext : nextColumns r (W + 1) = columnSum (output r) (W + 1) := by
    funext i
    simp only [nextColumns, hr0, if_true]
  change carry (nextColumns q W) (W + 1) = 0 ∧
    carry (nextColumns (nextColumns q W) (W + 1)) (W + 1) = 0
  rw [hrow, hnext]
  exact ⟨hr0, hs0⟩

/-- The SAME selected head13 branch supplies every input of the
necessity bridge. Its oldest time is t-4, hence at least106. -/
private theorem selected_head13_ancestry
    (t W : Nat) (g : Nat → Nat)
    (ht : 110 ≤ t)
    (hg : Canonical (orbit 196 (t - 2)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 2 < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0)
    (hguard : Direct196History100.SourceGuard (columnSum g W) W)
    (h13 : columnSum g W 0 = 13) :
    HeadThirteenAncestry (t - 2) W g := by
  obtain ⟨p, P, h, H, hp, hh, hPW, hpout, hp6, hpback, hHP, hPG, hmodes⟩ :=
    TwoEntryTwoAncestorBoundary.actual_head_thirteen_two_ancestors
      (t - 2) W g (by omega) hg h13
  subst P
  have hclock : t - 2 - 2 = t - 4 := by omega
  have hh4 : Canonical (orbit 196 (t - 4)) h H := by
    simpa only [hclock] using hh
  have hage : 106 ≤ t - 4 := by omega
  obtain ⟨a, V, ha, hwidth, _hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 4)
  have hHV := (SevenColumnKernel.PalindromeBridge.canonical_unique hh4 ha).1
  rw [← hHV] at hwidth
  have hH3 : 3 ≤ H := by omega
  obtain ⟨hrout, hsout⟩ := later_zero_carries t W g (by omega) hg hgrow hlater
  obtain ⟨_hHPsaved, _hPGsaved, growing, hprojection⟩ :=
    incoming_digits_projection
      (orbit 196 (t - 2 - 2)) (orbit 196 (t - 2 - 1))
      (orbit 196 (t - 2)) H W h p g hh hp hg hHP hPG hH3 hmodes
      hpout hp6 hpback hgrow h13 hrout hsout hguard
  have hsurvives := actual_guard_survives
    (t - 4) H W h (columnSum p W) (columnSum g W) growing
    (by omega) hh4 hprojection.1
  refine ⟨p, W, h, H, hp, hh, rfl, hpout, hp6, hpback, hHP, hPG,
    hmodes, ?_, hH3, growing, hprojection, hsurvives.2⟩
  omega

/-- Exactly the original seven first-hit inputs. The complete old
result is returned first. The additional head13 condition is internal
to the SAME already-selected k=2 witness; no head is removed. -/
theorem first_hit_two_source_compatibility
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d := by
  have hOld := first_hit_two_source_residual t L d ht hcan hfirst hpal
  refine ⟨hOld, ?_⟩
  rcases hOld.2 with hover | hnongrowth
  · exact Or.inl hover
  · obtain ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hentry, hresidual⟩ :=
      hnongrowth
    refine Or.inr
      ⟨hz, hlow, k, g, W, e, hk, hk4, hg, hgrow, hlater, hentry, hresidual, ?_⟩
    intro hk2 h13
    subst k
    exact selected_head13_ancestry t W g ht hg hgrow hlater
      (hresidual rfl).2.1 h13

#print axioms HeadThirteenAncestry
#print axioms CompatibleEntryCases
#print axioms first_hit_two_source_compatibility

end Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
