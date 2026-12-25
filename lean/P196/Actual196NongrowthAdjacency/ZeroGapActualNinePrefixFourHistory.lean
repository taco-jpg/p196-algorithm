import P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth
import P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

/-!
Actual two-step ancestry for the late196 nine-prefix/four-marker branch.
Canonical representations and complete finite joins supply the earlier rows.
Existing physical prefix theorems retain all correlated source/carry profiles.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem canonical_pair_next_agreement
    (n : Nat) (d e q : Nat → Nat) (U W : Nat)
    (hd : Canonical n d U) (he : Canonical (step n) e W)
    (hrep : ∀ i, i < U → columnSum d U i = q i) :
    nextWidth q U = W ∧
      ∀ i, i < W → nextColumns q U i = columnSum e W i := by
  obtain ⟨f, hf, hfr⟩ := representation_next n d q U hd hrep
  have hwidth : nextWidth q U = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step n) f (nextWidth q U) hf).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (step n) e W he)
  have hfW : Canonical (step n) f W := by
    simpa only [hwidth] using hf
  have hpairs : ∀ i, i < W → columnSum f W i = columnSum e W i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (step n) (step n) f e W hfW he).mp rfl
  refine ⟨hwidth, ?_⟩
  intro i hi
  have hi' : i < nextWidth q U := by omega
  have hr := hfr i hi'
  rw [hwidth] at hr
  exact hr.symm.trans (hpairs i hi)

private theorem actual196_two_predecessor_rows
    (k : Nat) (hk : 50 ≤ k) (d p : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 k) d L)
    (hrep : ∀ i, i < L → columnSum d L i = p i) :
    ∃ (d2 d1 a b : Nat → Nat) (U W : Nat),
      Canonical (orbit 196 (k-2)) d2 U ∧
      Canonical (orbit 196 (k-1)) d1 W ∧
      (∀ i, i < U → columnSum d2 U i = a i) ∧
      (∀ i, i < W → columnSum d1 W i = b i) ∧
      Admissible U a ∧ Admissible W b ∧ 4 ≤ U ∧ 4 ≤ W ∧
      nextWidth a U = W ∧
      (∀ i, i < W → nextColumns a U i = b i) ∧
      nextWidth b W = L ∧
      (∀ i, i < L → nextColumns b W i = p i) ∧
      value a U = orbit 196 (k-1) ∧
      value b W = orbit 196 k ∧ value p L = orbit 196 (k+1) := by
  obtain ⟨d2, U, hd2, hUlow, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-2)
  obtain ⟨d1, W, hd1, hWlow, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-1)
  have hU4 : 4 ≤ U := by omega
  have hW4 : 4 ≤ W := by omega
  let a : Nat → Nat := columnSum d2 U
  let b : Nat → Nat := columnSum d1 W
  have hrepA : ∀ i, i < U → columnSum d2 U i = a i := fun _ _ => rfl
  have hrepB : ∀ i, i < W → columnSum d1 W i = b i := fun _ _ => rfl
  have ha : Admissible U a :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-2)) d2 U hd2
  have hb : Admissible W b :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-1)) d1 W hd1
  have hstep2 : step (orbit 196 (k-2)) = orbit 196 (k-1) := by
    change orbit 196 ((k-2)+1) = orbit 196 (k-1)
    congr 1 <;> omega
  have hstep1 : step (orbit 196 (k-1)) = orbit 196 k := by
    change orbit 196 ((k-1)+1) = orbit 196 k
    congr 1 <;> omega
  have hd1step : Canonical (step (orbit 196 (k-2))) d1 W := by
    rw [hstep2]
    exact hd1
  have hdstep : Canonical (step (orbit 196 (k-1))) d L := by
    rw [hstep1]
    exact hcan
  obtain ⟨hwAB, hAB⟩ := canonical_pair_next_agreement
    (orbit 196 (k-2)) d2 d1 a U W hd2 hd1step hrepA
  obtain ⟨hwBP, hBP⟩ := canonical_pair_next_agreement
    (orbit 196 (k-1)) d1 d b W L hd1 hdstep hrepB
  have hab : ∀ i, i < W → nextColumns a U i = b i := hAB
  have hbp : ∀ i, i < L → nextColumns b W i = p i := by
    intro i hi
    exact (hBP i hi).trans (hrep i hi)
  have hva : value a U = orbit 196 (k-1) :=
    (step_eq_word_value (orbit 196 (k-2)) d2 a U hd2 hrepA).symm.trans hstep2
  have hvb : value b W = orbit 196 k :=
    (step_eq_word_value (orbit 196 (k-1)) d1 b W hd1 hrepB).symm.trans hstep1
  have hvp : value p L = orbit 196 (k+1) :=
    (step_eq_word_value (orbit 196 k) d p L hcan hrep).symm
  exact ⟨d2, d1, a, b, U, W, hd2, hd1, hrepA, hrepB,
    ha, hb, hU4, hW4, hwAB, hab, hwBP, hbp, hva, hvb, hvp⟩

/-- The actual current196 source keeps its complete nongrowth entry and
two genuine earlier canonical rows. Every finite join and every correlated
physical profile uses these SAME rows. If the immediately previous row grew,
its own actual predecessor has the full thirteen/five/nine entry. -/
theorem actual196_nine_prefix_four_predecessor_history
    (k : Nat) (hk : 50 ≤ k) (d p : Nat → Nat) (L j : Nat)
    (hcan : Canonical (orbit 196 k) d L)
    (hrep : ∀ i, i < L → columnSum d L i = p i)
    (hj0 : 4 ≤ j) (hj : j+1 < L)
    (h0 : nextColumns p L 0 = 9)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 10)
    (hpre : ∀ i, 3 ≤ i → i < j → nextColumns p L i = 9)
    (hfour : nextColumns p L j = 4) :
    Admissible L p ∧ carry p L = 0 ∧ nextWidth p L = L ∧
      NineNineTenNineNongrowthEntry p L ∧
      ∃ (d2 d1 a b : Nat → Nat) (U W : Nat),
        Canonical (orbit 196 (k-2)) d2 U ∧
        Canonical (orbit 196 (k-1)) d1 W ∧
        (∀ i, i < U → columnSum d2 U i = a i) ∧
        (∀ i, i < W → columnSum d1 W i = b i) ∧
        Admissible U a ∧ Admissible W b ∧ 4 ≤ U ∧ 4 ≤ W ∧
        nextWidth a U = W ∧
        (∀ i, i < W → nextColumns a U i = b i) ∧
        nextWidth b W = L ∧
        (∀ i, i < L → nextColumns b W i = p i) ∧
        value a U = orbit 196 (k-1) ∧
        value b W = orbit 196 k ∧ value p L = orbit 196 (k+1) ∧
        SecondPredecessorSupport b W p L ∧
        (carry b W = 1 →
          U = W ∧ ThirteenFiveNinePredecessorEntry a U) := by
  have hc : carry p L = 0 :=
    actual196_nine_prefix_four_output_is_nongrowth
      k hk d p L j hcan hrep hj0 hj h0 h1 h2 hpre hfour
  have hwP : nextWidth p L = L := by
    simp only [nextWidth, hc, if_pos]
  have h3 : nextColumns p L 3 = 9 := hpre 3 (by decide) (by omega)
  obtain ⟨d2, d1, a, b, U, W, hd2, hd1, hrepA, hrepB,
      ha, hb, hU4, hW4, hwAB, hab, hwBP, hbp, hva, hvb, hvp⟩ :=
    actual196_two_predecessor_rows k hk d p L hcan hrep
  obtain ⟨hp, hentry, hsupport⟩ :=
    nine_nine_ten_nine_two_predecessor_structure
      b p W L hb hW4 hwBP hbp hc h0 h1 h2 h3
  have hthird : carry b W = 1 →
      U = W ∧ ThirteenFiveNinePredecessorEntry a U := by
    intro hbg
    rcases hsupport with hng | hg
    · have hzero : carry b W = 0 := hng.1
      exact False.elim (by omega)
    · rcases hg with ⟨_, _, _, _, hcases⟩
      have hhead : b 0 = 13 ∧ b 1 = 5 ∧ b 2 = 9 ∧
          (b 3 = 9 ∨ b 3 = 14) := by
        rcases hcases with ⟨_, hprofile, _⟩ | ⟨_, hprofile⟩
        · exact ⟨hprofile.1, hprofile.2.1, hprofile.2.2.1,
            Or.inr hprofile.2.2.2.1⟩
        · exact ⟨hprofile.1, hprofile.2.1, hprofile.2.2.1,
            Or.inl hprofile.2.2.2.1⟩
      have ha0 : nextColumns a U 0 = 13 :=
        (hab 0 (by omega)).trans hhead.1
      have ha1 : nextColumns a U 1 = 5 :=
        (hab 1 (by omega)).trans hhead.2.1
      have ha2 : nextColumns a U 2 = 9 :=
        (hab 2 (by omega)).trans hhead.2.2.1
      have ha3 : nextColumns a U 3 = 9 ∨ nextColumns a U 3 = 14 := by
        rcases hhead.2.2.2 with h9 | h14
        · exact Or.inl ((hab 3 (by omega)).trans h9)
        · exact Or.inr ((hab 3 (by omega)).trans h14)
      have hearlier := thirteen_five_nine_predecessor_entry
        a U ha hU4 ha0 ha1 ha2 ha3
      exact ⟨hearlier.2.1.symm.trans hwAB, hearlier⟩
  refine ⟨hp, hc, hwP, hentry, ?_⟩
  exact ⟨d2, d1, a, b, U, W, hd2, hd1, hrepA, hrepB,
    ha, hb, hU4, hW4, hwAB, hab, hwBP, hbp, hva, hvb, hvp,
    hsupport, hthird⟩

#print axioms actual196_nine_prefix_four_predecessor_history

end P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory
