import P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry

/-!
SOURCE_ONLY_NATIVE_PENDING.
Attach the full four-row 13,5,9 restriction to the actual decimal196 orbit.
The target output forces A>=5 from admissibility, symmetry and centre parity.
The accepted bound 2*A<=k+7 then provides k>=3. The three earlier rows and
all finite joins are constructed. No width, time or incoming-clock premise
is added to the supplied actual canonical representation and output prefix.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem admissible_prefix_width_at_least_five
    (a : Nat → Nat) (A : Nat) (ha : Admissible A a)
    (h0 : a 0 = 13) (h1 : a 1 = 5) (h2 : a 2 = 9)
    (h3 : a 3 = 9 ∨ a 3 = 14) :
    5 ≤ A := by
  have hPositive : 0 < A := ha.1
  apply Classical.byContradiction
  intro hSmall
  have hCases : A = 1 ∨ A = 2 ∨ A = 3 ∨ A = 4 := by omega
  rcases hCases with hOne | hTwo | hThree | hFour
  · have hMiddle : 0 = A-1-0 := by omega
    have hEven := ha.2.2.2.2 0 ha.1 hMiddle
    rw [h0] at hEven
    omega
  · have hIndex : A-1-0 = 1 := by omega
    have hSymm := ha.2.2.2.1 0 ha.1
    rw [hIndex, h0, h1] at hSymm
    omega
  · have hIndex : A-1-0 = 2 := by omega
    have hSymm := ha.2.2.2.1 0 ha.1
    rw [hIndex, h0, h2] at hSymm
    omega
  · have hIndex : A-1-0 = 3 := by omega
    have hSymm := ha.2.2.2.1 0 ha.1
    rw [hIndex, h0] at hSymm
    rcases h3 with hNine | hFourteen <;> omega

private theorem target_width_at_least_five
    (a : Nat → Nat) (A : Nat) (ha : Admissible A a)
    (h0 : nextColumns a A 0 = 13)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14) :
    5 ≤ A := by
  have haNG : carry a A = 0 := by
    by_cases hn : carry a A = 0
    · exact hn
    · have hb := carry_bounded a A ha.2.2.1 A (Nat.le_refl A)
      have hG : carry a A = 1 := by omega
      have hOuter := next_column_overflow_outer a A ha.1 hG
      have hLow : carry a 1 = a 0/10 := by
        simp only [carry, Nat.add_zero]
      have hBound := ha.2.2.1 0 ha.1
      omega
  have hWidth : nextWidth a A = A := by
    simp only [nextWidth, haNG, if_pos]
  have hNext : Admissible A (nextColumns a A) := by
    simpa only [hWidth] using NormalizationBridge.admissible_next a A ha
  exact admissible_prefix_width_at_least_five
    (nextColumns a A) A hNext h0 h1 h2 h3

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

/-- The supplied actual196 source retains its complete entry predicate
and forces the fourth output9, source coefficient9 and actual carry cuts.
The target prefix itself provides the width and every required earlier time. -/
theorem actual196_thirteen_five_nine_fourth_nine
    (k : Nat) (d a : Nat → Nat) (A : Nat)
    (hcan : Canonical (orbit 196 k) d A)
    (hrep : ∀ i, i < A → columnSum d A i = a i)
    (h0 : nextColumns a A 0 = 13)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14) :
    ThirteenFiveNinePredecessorEntry a A ∧
    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧
    carry a 4 = 1 ∧ carry a (A-4) = 0 := by
  have ha : Admissible A a :=
    NormalizationBridge.admissible_congr A (columnSum d A) a
      (NormalizationBridge.canonical_admissible (orbit 196 k) d A hcan) hrep
  have hA : 5 ≤ A := target_width_at_least_five a A ha h0 h1 h2 h3
  obtain ⟨e, V, he, _, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hVA : V = A :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e V he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 k) d A hcan)
  have hk3 : 3 ≤ k := by omega
  obtain ⟨d3, R, hd3, _, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-3)
  obtain ⟨d2, H, hd2, _, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-2)
  obtain ⟨d1, Q, hd1, _, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-1)
  let r : Nat → Nat := columnSum d3 R
  let h : Nat → Nat := columnSum d2 H
  let q : Nat → Nat := columnSum d1 Q
  have hr : Admissible R r :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-3)) d3 R hd3
  have hh : Admissible H h :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-2)) d2 H hd2
  have hq : Admissible Q q :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-1)) d1 Q hd1
  have hstep32 : step (orbit 196 (k-3)) = orbit 196 (k-2) := by
    change orbit 196 ((k-3)+1) = orbit 196 (k-2)
    congr 1 <;> omega
  have hstep21 : step (orbit 196 (k-2)) = orbit 196 (k-1) := by
    change orbit 196 ((k-2)+1) = orbit 196 (k-1)
    congr 1 <;> omega
  have hstep10 : step (orbit 196 (k-1)) = orbit 196 k := by
    change orbit 196 ((k-1)+1) = orbit 196 k
    congr 1 <;> omega
  obtain ⟨hwRH, hrh⟩ := canonical_pair_step
    (orbit 196 (k-3)) (orbit 196 (k-2)) d3 d2 r h R H hd3 hd2
    (fun _ _ => rfl) (fun _ _ => rfl) hstep32
  obtain ⟨hwHQ, hhq⟩ := canonical_pair_step
    (orbit 196 (k-2)) (orbit 196 (k-1)) d2 d1 h q H Q hd2 hd1
    (fun _ _ => rfl) (fun _ _ => rfl) hstep21
  obtain ⟨hwQA, hqa⟩ := canonical_pair_step
    (orbit 196 (k-1)) (orbit 196 k) d1 d q a Q A hd1 hcan
    (fun _ _ => rfl) hrep hstep10
  exact thirteen_five_nine_four_row_entry_has_fourth_nine
    r h q a R H Q A hr hh hq ha hA hwRH hrh hwHQ hhq hwQA hqa
    h0 h1 h2 h3

/-- The fourth14 alternative is impossible for the SAME actual196 source;
no separate width, incoming-clock or time hypothesis is required. -/
theorem actual196_thirteen_five_nine_fourteen_impossible
    (k : Nat) (d a : Nat → Nat) (A : Nat)
    (hcan : Canonical (orbit 196 k) d A)
    (hrep : ∀ i, i < A → columnSum d A i = a i)
    (h0 : nextColumns a A 0 = 13)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 14) : False := by
  have hResult := actual196_thirteen_five_nine_fourth_nine
    k d a A hcan hrep h0 h1 h2 (Or.inr h3)
  have hNine : nextColumns a A 3 = 9 := hResult.2.1
  omega

/-- No canonical paired row of the original decimal196 orbit begins
13,5,9,14. The preceding actual transition is constructed, with no added
width, time, incoming-clock or predecessor-existence premise. -/
theorem actual196_pair_thirteen_five_nine_fourteen_impossible
    (k : Nat) (d a : Nat → Nat) (A : Nat)
    (hcan : Canonical (orbit 196 k) d A)
    (hrep : ∀ i, i < A → columnSum d A i = a i)
    (h0 : a 0 = 13) (h1 : a 1 = 5) (h2 : a 2 = 9)
    (h3 : a 3 = 14) : False := by
  have ha : Admissible A a :=
    NormalizationBridge.admissible_congr A (columnSum d A) a
      (NormalizationBridge.canonical_admissible (orbit 196 k) d A hcan) hrep
  have hA : 5 ≤ A :=
    admissible_prefix_width_at_least_five a A ha h0 h1 h2 (Or.inr h3)
  obtain ⟨e, V, he, _, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hVA : V = A :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e V he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 k) d A hcan)
  have hk1 : 1 ≤ k := by omega
  obtain ⟨d1, Q, hd1, _, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-1)
  let q : Nat → Nat := columnSum d1 Q
  have hStep : step (orbit 196 (k-1)) = orbit 196 k := by
    change orbit 196 ((k-1)+1) = orbit 196 k
    congr 1 <;> omega
  obtain ⟨hw, hqa⟩ := canonical_pair_step
    (orbit 196 (k-1)) (orbit 196 k) d1 d q a Q A hd1 hcan
    (fun _ _ => rfl) hrep hStep
  have hOutput0 : nextColumns q Q 0 = 13 := (hqa 0 (by omega)).trans h0
  have hOutput1 : nextColumns q Q 1 = 5 := (hqa 1 (by omega)).trans h1
  have hOutput2 : nextColumns q Q 2 = 9 := (hqa 2 (by omega)).trans h2
  have hOutput3 : nextColumns q Q 3 = 14 := (hqa 3 (by omega)).trans h3
  exact actual196_thirteen_five_nine_fourteen_impossible
    (k-1) d1 q Q hd1 (fun _ _ => rfl) hOutput0 hOutput1 hOutput2 hOutput3

#print axioms actual196_thirteen_five_nine_fourth_nine
#print axioms actual196_thirteen_five_nine_fourteen_impossible
#print axioms actual196_pair_thirteen_five_nine_fourteen_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine
