import P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory
import P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine

/-!
SOURCE_ONLY_NATIVE_PENDING.

Actual five-row support for the residual17/16/2 tail, conditional on the
SAME immediate predecessor growing. All earlier rows are canonical rows
of the196 orbit. The width supplies the needed times; the nongrowing
immediate-predecessor branch is not excluded.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenGrowingFiveRowSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry
open P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The two possible complete clocks for the SAME five rows. The
nongrowing-q branch keeps its accepted entry profiles and fourth4.
The growing-q branch keeps its forced outer15. -/
def GrowingFiveRowClockCases
    (r q a b p : Nat → Nat) (R Q A B L : Nat) : Prop :=
  (carry r R = 1 ∧ carry q Q = 0 ∧ carry a A = 0 ∧
    carry b B = 1 ∧ carry p L = 0 ∧
    Q = R+1 ∧ A = Q ∧ B = A ∧ L = B+1 ∧
    SixTwelveFourteenNongrowthEntry q Q ∧
    ThreeSixSevenGrowingEntry r R ∧ q 3 = 4) ∨
  (carry r R = 0 ∧ carry q Q = 1 ∧ carry a A = 0 ∧
    carry b B = 1 ∧ carry p L = 0 ∧
    R = Q ∧ A = Q+1 ∧ B = A ∧ L = B+1 ∧ q 0 = 15)

private theorem canonical_pair_step
    (n m : Nat) (d e p q : Nat → Nat) (L W : Nat)
    (hd : Canonical n d L) (he : Canonical m e W)
    (hp : ∀ i, i < L → columnSum d L i = p i)
    (hq : ∀ i, i < W → columnSum e W i = q i)
    (hstep : step n = m) :
    nextWidth p L = W ∧
      ∀ i, i < W → nextColumns p L i = q i := by
  obtain ⟨f, hf, hfr⟩ := representation_next n d p L hd hp
  have hfTime : Canonical m f (nextWidth p L) := by
    simpa only [hstep] using hf
  have hw : nextWidth p L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      m f (nextWidth p L) hfTime).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical m e W he)
  have hfW : Canonical m f W := by
    simpa only [hw] using hfTime
  have hPair : ∀ i, i < W → columnSum f W i = columnSum e W i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      m m f e W hfW he).mp rfl
  refine ⟨hw, ?_⟩
  intro i hi
  have hi' : i < nextWidth p L := by omega
  have hOutput := hfr i hi'
  rw [hw] at hOutput
  exact hOutput.symm.trans ((hPair i hi).trans (hq i hi))

private theorem outer_fifteen_forces_nongrowth
    (r : Nat → Nat) (R : Nat) (hr : Admissible R r)
    (h0 : nextColumns r R 0 = 15) : carry r R = 0 := by
  by_cases hn : carry r R = 0
  · exact hn
  · have hb := carry_bounded r R hr.2.2.1 R (Nat.le_refl R)
    have hg : carry r R = 1 := by omega
    have he := next_column_overflow_outer r R hr.1 hg
    have hlow : carry r 1 = r 0/10 := by
      simp only [carry, Nat.add_zero]
    rw [h0, hlow] at he
    have impossible (x : Nat) : 15+10*(x/10) ≠ x+1 := by omega
    exact False.elim (impossible (r 0) he)

/-- The target geometry constructs the complete earlier canonical chain.
Only the growing b-to-p branch receives the two-clock-pattern conclusion.
The extra incoming edge needed to exclude two earlier nongrowth clocks is
constructed internally from the actual orbit. -/
theorem actual196_residual_growing_five_row_support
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
          GrowingFiveRowClockCases r q a b p R Q A B L) := by
  obtain ⟨e, V, he, _, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hVL : V = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e V he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 k) d L hcan)
  have hk77 : 77 ≤ k := by omega
  obtain ⟨hp, hpNG, hpWidth, hpEntry,
    da, db, a, b, A, B, hda, hdb, hrepA, hrepB,
    ha, hb, hA4, hB4, hwAB, hab, hwBP, hbp,
    hva, hvb, hvp, hSupport, hPast⟩ :=
    actual196_nine_prefix_four_predecessor_history
      k (by omega) d p L j hcan hrep (by omega) (by omega)
      hhead.1 hhead.2.1 hhead.2.2 hNines hTail.1
  obtain ⟨dr, R, hdr, hRLower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-4)
  obtain ⟨dq, Q, hdq, hQLower, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-3)
  let r : Nat → Nat := columnSum dr R
  let q : Nat → Nat := columnSum dq Q
  have hrepR : ∀ i, i < R → columnSum dr R i = r i :=
    fun _ _ => rfl
  have hrepQ : ∀ i, i < Q → columnSum dq Q i = q i :=
    fun _ _ => rfl
  have hr : Admissible R r :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-4)) dr R hdr
  have hq : Admissible Q q :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-3)) dq Q hdq
  have hR4 : 4 ≤ R := by omega
  have hQ4 : 4 ≤ Q := by omega
  have hstepRQ : step (orbit 196 (k-4)) = orbit 196 (k-3) := by
    change orbit 196 ((k-4)+1) = orbit 196 (k-3)
    congr 1 <;> omega
  have hstepQA : step (orbit 196 (k-3)) = orbit 196 (k-2) := by
    change orbit 196 ((k-3)+1) = orbit 196 (k-2)
    congr 1 <;> omega
  obtain ⟨hwRQ, hrq⟩ := canonical_pair_step
    (orbit 196 (k-4)) (orbit 196 (k-3)) dr dq r q R Q
    hdr hdq hrepR hrepQ hstepRQ
  obtain ⟨hwQA, hqa⟩ := canonical_pair_step
    (orbit 196 (k-3)) (orbit 196 (k-2)) dq da q a Q A
    hdq hda hrepQ hrepA hstepQA
  have hvr : value r R = orbit 196 (k-3) :=
    (step_eq_word_value (orbit 196 (k-4)) dr r R hdr hrepR).symm.trans hstepRQ
  have hvq : value q Q = orbit 196 (k-2) :=
    (step_eq_word_value (orbit 196 (k-3)) dq q Q hdq hrepQ).symm.trans hstepQA
  refine ⟨hk77, hp, hpNG, hpWidth, hpEntry,
    dr, dq, da, db, r, q, a, b, R, Q, A, B,
    hdr, hdq, hda, hdb, hrepR, hrepQ, hrepA, hrepB,
    hr, hq, ha, hb, hR4, hQ4, hA4, hB4,
    hwRQ, hrq, hwQA, hqa, hwAB, hab, hwBP, hbp,
    hvr, hvq, hva, hvb, hvp, hSupport, ?_⟩
  intro hbG
  obtain ⟨hAB, _⟩ := hPast hbG
  have hLB : L = B+1 := by
    simpa only [nextWidth, hbG, Nat.one_ne_zero, if_false] using hwBP.symm
  have hA5 : 5 ≤ A := by omega
  rcases hSupport with hNG | ⟨_, _, hp1, hp2, hCases⟩
  · have hZero : carry b B = 0 := hNG.1
    omega
  · have hBHeads : b 0 = 13 ∧ b 1 = 5 ∧ b 2 = 9 ∧
        (b 3 = 9 ∨ b 3 = 14) := by
      rcases hCases with hFour | hNine
      · have hProfile := hFour.2.1
        exact ⟨hProfile.1, hProfile.2.1, hProfile.2.2.1,
          Or.inr hProfile.2.2.2.1⟩
      · have hProfile := hNine.2
        exact ⟨hProfile.1, hProfile.2.1, hProfile.2.2.1,
          Or.inl hProfile.2.2.2.1⟩
    obtain ⟨hb0, hb1, hb2, hb3Cases⟩ := hBHeads
    have hOut0 : nextColumns a A 0 = 13 :=
      (hab 0 (by omega)).trans hb0
    have hOut1 : nextColumns a A 1 = 5 :=
      (hab 1 (by omega)).trans hb1
    have hOut2 : nextColumns a A 2 = 9 :=
      (hab 2 (by omega)).trans hb2
    have hOut3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14 := by
      rcases hb3Cases with hNine | hFourteen
      · exact Or.inl ((hab 3 (by omega)).trans hNine)
      · exact Or.inr ((hab 3 (by omega)).trans hFourteen)
    obtain ⟨hAEntry, hOutputNine, ha3, haLow4, haHigh4⟩ :=
      actual196_thirteen_five_nine_fourth_nine
        (k-2) da a A hda hrepA hOut0 hOut1 hOut2 hOut3
    have hb3 : b 3 = 9 := (hab 3 (by omega)).symm.trans hOutputNine
    have hLast : p 3 = 9 ∧
        PrefixCarryProfile b B 13 5 9 9 1 0 0 0 0 1 1 1 := by
      rcases hCases with hFour | hNine
      · have hFourteen : b 3 = 14 := hFour.2.1.2.2.2.1
        omega
      · exact hNine
    obtain ⟨hp3, hBProfile⟩ := hLast
    have hAEntryRetained := hAEntry
    rcases hAEntry with
      ⟨haNG, _, ha0, ha1, ha2,
        ⟨haLow1, haLow2, haLow3⟩, ⟨haHigh1, haHigh2, haHigh3⟩, _⟩
    have hAProfile : PrefixCarryProfile a A 6 12 14 9 0 1 1 1 1 1 0 0 :=
      ⟨ha0, ha1, ha2, ha3, haLow1, haLow2, haLow3, haLow4,
        haHigh1, haHigh2, haHigh3, haHigh4⟩
    refine ⟨hAEntryRetained, ha3, hAProfile, hBProfile, hp1, hp2, hp3, ?_⟩
    dsimp only [GrowingFiveRowClockCases]
    obtain ⟨_, hQCases⟩ := thirteen_five_nine_incoming_clock_split
      q a Q A hq ha hA5 hwQA hqa hOut0 hOut1 hOut2 (Or.inl hOutputNine)
    rcases hQCases with hqNG | ⟨hqG, _, _, _, _⟩
    · obtain ⟨ds, S, hds, _, _⟩ :=
        DecimalWidthGrowth.numeric196_width_bounds (k-5)
      let s : Nat → Nat := columnSum ds S
      have hrepS : ∀ i, i < S → columnSum ds S i = s i :=
        fun _ _ => rfl
      have hs : Admissible S s :=
        NormalizationBridge.canonical_admissible (orbit 196 (k-5)) ds S hds
      have hstepSR : step (orbit 196 (k-5)) = orbit 196 (k-4) := by
        change orbit 196 ((k-5)+1) = orbit 196 (k-4)
        congr 1 <;> omega
      obtain ⟨hwSR, hsr⟩ := canonical_pair_step
        (orbit 196 (k-5)) (orbit 196 (k-4)) ds dr s r S R
        hds hdr hrepS hrepR hstepSR
      obtain ⟨_, hQEntry, hREntry, _, _, hAQ, hQR,
        _, _, hq3, _, _, _, _⟩ :=
        thirteen_five_nine_nongrowth_ancestry_entry
          s r q a S R Q A hs hr hq ha hA5
          hwSR hsr hwRQ hrq hwQA hqa hqNG
          hOut0 hOut1 hOut2 (Or.inl hOutputNine)
      exact Or.inl ⟨hREntry.1, hqNG, haNG, hbG, hpNG,
        hQR, hAQ, hAB.symm, hLB, hQEntry, hREntry, hq3⟩
    · have hqOut0 : nextColumns q Q 0 = 6 :=
        (hqa 0 (by omega)).trans ha0
      have hqOut1 : nextColumns q Q 1 = 12 :=
        (hqa 1 (by omega)).trans ha1
      have hqOut2 : nextColumns q Q 2 = 14 :=
        (hqa 2 (by omega)).trans ha2
      obtain ⟨hq0, _, _, _, _, _⟩ :=
        growing_six_twelve_fourteen_prefix_profile
          q Q hq hQ4 hqG hqOut0 hqOut1 hqOut2
      have hrOut0 : nextColumns r R 0 = 15 :=
        (hrq 0 (by omega)).trans hq0
      have hrNG : carry r R = 0 :=
        outer_fifteen_forces_nongrowth r R hr hrOut0
      have hRQ : R = Q := by
        simpa only [nextWidth, hrNG, if_pos] using hwRQ
      have hQA : A = Q+1 := by
        simpa only [nextWidth, hqG, Nat.one_ne_zero, if_false] using hwQA.symm
      exact Or.inr ⟨hrNG, hqG, haNG, hbG, hpNG,
        hRQ, hQA, hAB.symm, hLB, hq0⟩

#print axioms actual196_residual_growing_five_row_support

end P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenGrowingFiveRowSupport
