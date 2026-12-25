import P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenResidualFiveRowClock
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthResidualExclusion

/-!
SOURCE_ONLY_NATIVE_PENDING.
The complete actual five-row conclusion and growing-b restriction are retained.
Under the SAME nongrowing b and the explicit p1=9 guard, the remaining clock
pattern and outer coefficients are necessary. No actual entry is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenNongrowingBClock

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenResidualFiveRowClock
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthResidualExclusion
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem nongrowth_outer_linear
    (r : Nat → Nat) (R : Nat) (hr : Admissible R r)
    (hNG : carry r R = 0) :
    nextColumns r R 0 = 2*r 0+carry r (R-1) := by
  obtain ⟨_, _, _, _, hhigh, he⟩ := nongrowth_outer_info r R hr hNG
  have hsum : r 0+carry r (R-1) < 10 := by omega
  have hsmall : r 0 < 10 := by omega
  rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hsum] at he
  omega

theorem actual196_residual_nongrowing_b_clock_restriction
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
            R = Q ∧ A = Q+1 ∧ B = A ∧ L = B+1 ∧ q 0 = 15)) ∧
        (carry b B = 0 → p 1 = 9 →
          carry r R = 0 ∧ carry q Q = 1 ∧ carry a A = 0 ∧
          R = Q ∧ A = Q+1 ∧ B = A ∧ L = B ∧
          r 0 = 5 ∧ q 0 = 10 ∧ a 0 = 1 ∧ b 0 = 2) := by
  obtain ⟨hk77, hp, hpNG, hpWidth, hpEntry,
    dr, dq, da, db, r, q, a, b, R, Q, A, B,
    hdr, hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB,
    hr, hq, ha, hb, hR4, hQ4, hA4, hB4,
    hwRQ, hrq, hwQA, hqa, hwAB, hab, hwBP, hbp,
    hvr, hvq, hva, hvb, hvp, hSupport, hGrow⟩ :=
    actual196_residual_growing_five_row_clock_restriction
      k d p L j hcan hrep hj hgeom hhead hNines hTail
  refine ⟨hk77, hp, hpNG, hpWidth, hpEntry,
    dr, dq, da, db, r, q, a, b, R, Q, A, B,
    hdr, hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB,
    hr, hq, ha, hb, hR4, hQ4, hA4, hB4,
    hwRQ, hrq, hwQA, hqa, hwAB, hab, hwBP, hbp,
    hvr, hvq, hva, hvb, hvp, hSupport, hGrow, ?_⟩
  intro hbNG hpNine
  have hbHead : b 0 = 2 ∧ b 1 = 4 ∧ b 2 = 17 := by
    rcases hSupport with ⟨_, _, hcases⟩ | ⟨hbG, _⟩
    · rcases hcases with ⟨_, _, hlast⟩ | ⟨hpFourteen, _⟩
      · rcases hlast with ⟨_, hprofile⟩ | ⟨_, hprofile⟩
        · exact ⟨hprofile.1, hprofile.2.1, hprofile.2.2.1⟩
        · exact ⟨hprofile.1, hprofile.2.1, hprofile.2.2.1⟩
      · omega
    · omega
  have hLB : L = B := by
    simpa only [nextWidth, hbNG, if_pos] using hwBP.symm
  have haNG : carry a A = 0 := by
    by_cases hzero : carry a A = 0
    · exact hzero
    · have hbit := carry_bounded a A ha.2.2.1 A (Nat.le_refl A)
      have haG : carry a A = 1 := by omega
      exact False.elim
        (growing_two_four_seventeen_impossible a A ha (by omega) haG
          ((hab 0 hb.1).trans hbHead.1)
          ((hab 1 (by omega)).trans hbHead.2.1)
          ((hab 2 (by omega)).trans hbHead.2.2))
  have hBA : B = A := by
    simpa only [nextWidth, haNG, if_pos] using hwAB.symm
  have haOut0 : nextColumns a A 0 = 2 :=
    (hab 0 hb.1).trans hbHead.1
  have haOuter := nongrowth_outer_linear a A ha haNG
  have haHigh : carry a (A-1) ≤ 1 :=
    carry_bounded a A ha.2.2.1 (A-1) (by omega)
  have ha0 : a 0 = 1 := by omega
  have hqOut0 : nextColumns q Q 0 = 1 :=
    (hqa 0 ha.1).trans ha0
  have hqG : carry q Q = 1 := by
    have hbit := carry_bounded q Q hq.2.2.1 Q (Nat.le_refl Q)
    by_cases hzero : carry q Q = 0
    · exact False.elim (nongrowth_outer_not_one q Q hq hzero hqOut0)
    · omega
  have hAQ : A = Q+1 := by
    simpa only [nextWidth, hqG, Nat.one_ne_zero, if_false] using hwQA.symm
  have hqOuter := next_column_overflow_outer q Q hq.1 hqG
  rw [hqOut0] at hqOuter
  have hqLow : carry q 1 ≤ 1 :=
    carry_bounded q Q hq.2.2.1 1 (by omega)
  have hqPositive : 0 < q 0 := hq.2.1
  have hq0 : q 0 = 10 := by omega
  have hrOut0 : nextColumns r R 0 = 10 :=
    (hrq 0 hq.1).trans hq0
  have hrNG : carry r R = 0 := by
    by_cases hzero : carry r R = 0
    · exact hzero
    · have hbit := carry_bounded r R hr.2.2.1 R (Nat.le_refl R)
      have hrG : carry r R = 1 := by omega
      have hrOuter := next_column_overflow_outer r R hr.1 hrG
      rw [hrOut0] at hrOuter
      have hrBound : r 0 ≤ 18 := hr.2.2.1 0 hr.1
      have hrLow : carry r 1 ≤ 1 :=
        carry_bounded r R hr.2.2.1 1 (by omega)
      have hr0G : r 0 = 9 := by omega
      have hQR : Q = R+1 := by
        simpa only [nextWidth, hrG, Nat.one_ne_zero, if_false] using hwRQ.symm
      have hAR : A = R+2 := by omega
      have hBR : B = R+2 := by omega
      have hLR : L = R+2 := by omega
      have hRoom : j+6 < R := by omega
      have hp0 : p 0 = 4 := hpEntry.2.1
      exact False.elim (double_growth_residual_impossible
        r q a b p R j
        hr
        (by simpa only [hQR] using hq)
        (by simpa only [hAR] using ha)
        (by simpa only [hBR] using hb)
        (by simpa only [hLR] using hp)
        hrG
        (by simpa only [hQR] using hqG)
        (by simpa only [hAR] using haNG)
        (by simpa only [hBR] using hbNG)
        (by simpa only [hLR] using hpNG)
        (by simpa only [hQR] using hrq)
        (by simpa only [hQR, hAR] using hqa)
        (by simpa only [hAR, hBR] using hab)
        (by simpa only [hBR, hLR] using hbp)
        (by omega) hRoom
        ⟨hr0G, hq0, ha0, hbHead.1, hp0⟩ hpNine
        (by simpa only [hLR] using hhead)
        (by simpa only [hLR] using hNines)
        (by simpa only [hLR] using hTail))
  have hRQ : R = Q := by
    simpa only [nextWidth, hrNG, if_pos] using hwRQ
  have hrOuter := nongrowth_outer_linear r R hr hrNG
  have hrHigh : carry r (R-1) ≤ 1 :=
    carry_bounded r R hr.2.2.1 (R-1) (by omega)
  have hr0 : r 0 = 5 := by omega
  exact ⟨hrNG, hqG, haNG, hRQ, hAQ, hBA, hLB, hr0, hq0, ha0, hbHead.1⟩

#print axioms actual196_residual_nongrowing_b_clock_restriction

end P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenNongrowingBClock
