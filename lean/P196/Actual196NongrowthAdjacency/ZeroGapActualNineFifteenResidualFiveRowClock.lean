import P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenGrowingFiveRowSupport
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowResidualExclusion

/-! SOURCE_ONLY_NATIVE_PENDING. The complete actual five-row support is
retained. Under the SAME growing immediate predecessor, the G/NG/NG/G/NG
alternative is excluded and the NG/G/NG/G/NG alternative is necessary.
The nongrowing immediate-predecessor branch remains outside this exclusion. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenResidualFiveRowClock

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenGrowingFiveRowSupport
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowResidualExclusion
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem actual196_residual_growing_five_row_clock_restriction
    (k : Nat) (d p : Nat → Nat) (L j : Nat)
    (hcan : Canonical (orbit 196 k) d L)
    (hrep : ∀ i, i < L → columnSum d L i = p i)
    (hj : 14 ≤ j) (hgeom : L = 2*j+14)
    (hhead : nextColumns p L 0 = 9 ∧
      nextColumns p L 1 = 9 ∧ nextColumns p L 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p L i = 9)
    (hTail : nextColumns p L j = 4 ∧
      nextColumns p L (j+1) = 17 ∧ nextColumns p L (j+2) = 16 ∧
      nextColumns p L (j+3) = 5 ∧ nextColumns p L (j+4) = 9 ∧
      nextColumns p L (j+5) = 13 ∧ nextColumns p L (j+6) = 2) :
    77 ≤ k ∧ Admissible L p ∧ carry p L = 0 ∧ nextWidth p L = L ∧
      NineNineTenNineNongrowthEntry p L ∧
      ∃ (dr dq da db r q a b : Nat → Nat) (R Q A B : Nat),
        Canonical (orbit 196 (k-4)) dr R ∧
        Canonical (orbit 196 (k-3)) dq Q ∧
        Canonical (orbit 196 (k-2)) da A ∧
        Canonical (orbit 196 (k-1)) db B ∧
        (∀ i, i < R → columnSum dr R i = r i) ∧
        (∀ i, i < Q → columnSum dq Q i = q i) ∧
        (∀ i, i < A → columnSum da A i = a i) ∧
        (∀ i, i < B → columnSum db B i = b i) ∧
        Admissible R r ∧ Admissible Q q ∧
        Admissible A a ∧ Admissible B b ∧
        4 ≤ R ∧ 4 ≤ Q ∧ 4 ≤ A ∧ 4 ≤ B ∧
        nextWidth r R = Q ∧
        (∀ i, i < Q → nextColumns r R i = q i) ∧
        nextWidth q Q = A ∧
        (∀ i, i < A → nextColumns q Q i = a i) ∧
        nextWidth a A = B ∧
        (∀ i, i < B → nextColumns a A i = b i) ∧
        nextWidth b B = L ∧
        (∀ i, i < L → nextColumns b B i = p i) ∧
        value r R = orbit 196 (k-3) ∧
        value q Q = orbit 196 (k-2) ∧
        value a A = orbit 196 (k-1) ∧
        value b B = orbit 196 k ∧ value p L = orbit 196 (k+1) ∧
        SecondPredecessorSupport b B p L ∧
        (carry b B = 1 →
          ThirteenFiveNinePredecessorEntry a A ∧ a 3 = 9 ∧
          PrefixCarryProfile a A 6 12 14 9 0 1 1 1 1 1 0 0 ∧
          PrefixCarryProfile b B 13 5 9 9 1 0 0 0 0 1 1 1 ∧
          p 1 = 9 ∧ p 2 = 15 ∧ p 3 = 9 ∧
          (carry r R = 0 ∧ carry q Q = 1 ∧ carry a A = 0 ∧
            carry b B = 1 ∧ carry p L = 0 ∧
            R = Q ∧ A = Q+1 ∧ B = A ∧ L = B+1 ∧ q 0 = 15)) := by
  obtain ⟨hk77, hp, hpNG, hpWidth, hpEntry,
    dr, dq, da, db, r, q, a, b, R, Q, A, B,
    hdr, hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB,
    hr, hq, ha, hb, hR4, hQ4, hA4, hB4,
    hwRQ, hrq, hwQA, hqa, hwAB, hab, hwBP, hbp,
    hvr, hvq, hva, hvb, hvp, hSupport, hGrow⟩ :=
    actual196_residual_growing_five_row_support
      k d p L j hcan hrep hj hgeom hhead hNines hTail
  refine ⟨hk77, hp, hpNG, hpWidth, hpEntry,
    dr, dq, da, db, r, q, a, b, R, Q, A, B,
    hdr, hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB,
    hr, hq, ha, hb, hR4, hQ4, hA4, hB4,
    hwRQ, hrq, hwQA, hqa, hwAB, hab, hwBP, hbp,
    hvr, hvq, hva, hvb, hvp, hSupport, ?_⟩
  intro hbG
  obtain ⟨hAEntry, ha3, hAProfile, hBProfile, hp1, hp2, hp3, hCases⟩ :=
    hGrow hbG
  refine ⟨hAEntry, ha3, hAProfile, hBProfile, hp1, hp2, hp3, ?_⟩
  dsimp only [GrowingFiveRowClockCases] at hCases
  rcases hCases with hFirst | hRemaining
  · rcases hFirst with
      ⟨hrG, hqNG, haNG, hbGFirst, hpNGFirst,
        hQR, hAQ, hBA, hLB, hQEntry, hREntry, hq3⟩
    have hr0 : r 0 = 12 := hREntry.2.2.1
    have hq0 : q 0 = 3 := hQEntry.2.2.1
    have hq1 : q 1 = 6 := hQEntry.2.2.2.1
    have hq2 : q 2 = 7 := hQEntry.2.2.2.2.1
    have hp0 : p 0 = 4 := hpEntry.2.1
    subst hQR
    subst hAQ
    subst hBA
    subst hLB
    exact False.elim (five_row_residual_impossible
      r q a b p R j hr hq ha hb hp
      hrG hqNG haNG hbG hpNG hrq hqa hab hbp
      (by omega) (by omega)
      ⟨hr0, hq0, hAProfile.1, hBProfile.1, hp0⟩
      ⟨hq1, hAProfile.2.1, hBProfile.2.1, hp1⟩
      ⟨hq2, hAProfile.2.2.1, hBProfile.2.2.1, hp2⟩
      ⟨ha3, hBProfile.2.2.2.1, hp3⟩
      hhead hNines hTail)
  · exact hRemaining

#print axioms actual196_residual_growing_five_row_clock_restriction

end P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenResidualFiveRowClock
