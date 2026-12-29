import P196.Actual196FourteenSourceNineReturnSlice07

/-! SOURCE_ONLY_UNCOMPILED. Boundary741 and actual143 bit selection.
The accepted interior inverse uniqueness theorem is reused directly. -/
namespace P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open Actual196FourteenSourceNineReturnSlice
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

private theorem seven_four_one_nongrowing_source
    (s : List Nat) (h : SevenColumn.NoOverflow [7,4,1] s 0 0) :
    s=[3,12,0] := by
  have fixed : SevenColumn.NoOverflow [7,4,1] [3,12,0] 0 0 :=
    (SevenColumn.NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.nil _ _))))
  exact Actual196BSecondNongrowingRootOneNongrowingUniqueness.interior_nongrowing_unique
    [7,4,1] s [3,12,0] 0 0
    (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> decide)
    (by decide) (by decide) h fixed

private theorem fourteen_eight_three_nongrowing_source
    (s : List Nat) (h : SevenColumn.NoOverflow [14,8,3] s 0 0) :
    s=[7,4,1] := by
  have fixed : SevenColumn.NoOverflow [14,8,3] [7,4,1] 0 0 :=
    (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.nil _ _))))
  exact Actual196BSecondNongrowingRootOneNongrowingUniqueness.interior_nongrowing_unique
    [14,8,3] s [7,4,1] 0 0
    (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> decide)
    (by decide) (by decide) h fixed

private theorem fourteen_eight_twelve_nongrowing_source
    (s : List Nat) (h : SevenColumn.NoOverflow [14,8,12] s 0 0) :
    s=[7,4,6] := by
  have fixed : SevenColumn.NoOverflow [14,8,12] [7,4,6] 0 0 :=
    (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.nil _ _))))
  exact Actual196BSecondNongrowingRootOneNongrowingUniqueness.interior_nongrowing_unique
    [14,8,12] s [7,4,6] 0 0
    (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> decide)
    (by decide) (by decide) h fixed

private theorem fourteen_seventeen_three_nongrowing_source
    (s : List Nat) (h : SevenColumn.NoOverflow [14,17,3] s 0 0) :
    s=[7,8,11] := by
  have fixed : SevenColumn.NoOverflow [14,17,3] [7,8,11] 0 0 :=
    (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.nil _ _))))
  exact Actual196BSecondNongrowingRootOneNongrowingUniqueness.interior_nongrowing_unique
    [14,17,3] s [7,8,11] 0 0
    (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> decide)
    (by decide) (by decide) h fixed

private theorem fourteen_seventeen_twelve_nongrowing_source
    (s : List Nat) (h : SevenColumn.NoOverflow [14,17,12] s 0 0) :
    s=[7,8,16] := by
  have fixed : SevenColumn.NoOverflow [14,17,12] [7,8,16] 0 0 :=
    (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) (SevenColumn.NoOverflow.nil _ _))))
  exact Actual196BSecondNongrowingRootOneNongrowingUniqueness.interior_nongrowing_unique
    [14,17,12] s [7,8,16] 0 0
    (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> decide)
    (by decide) (by decide) h fixed

private theorem fourteen_eight_three_nongrowing_family
    (p z : Nat) (hp : p<2) (hz : z<2) (s : List Nat)
    (h : SevenColumn.NoOverflow [14,8+9*p,3+9*z] s 0 0) :
    s=[7,4+4*p,10*p+(3+9*z)/2] := by
  have pbits : p=0 ∨ p=1 := by omega
  have zbits : z=0 ∨ z=1 := by omega
  rcases pbits with rfl | rfl <;> rcases zbits with rfl | rfl
  · simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv] using
      fourteen_eight_three_nongrowing_source s h
  · simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv] using
      fourteen_eight_twelve_nongrowing_source s h
  · simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv] using
      fourteen_seventeen_three_nongrowing_source s h
  · simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv] using
      fourteen_seventeen_twelve_nongrowing_source s h

theorem actual196_seven_four_one_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[7,4,1]) : False := by
  have clock := actual_width_four_positive k W d hW hcanon
  obtain ⟨e,K,canE,widthE,joinE⟩ :=
    ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have adm : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  have widthMax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have K3 : 3≤K := by omega
  have image := (image_three q K W d (by omega) joinE).trans hprefix
  have mode := short_forward_nongrowing 7 [4,1] (by decide) (by decide)
    (seven_four_growing_impossible 1) q K adm
    (by change 3≤K; exact K3) image
  have KW : K=W := by simpa [nextWidth,mode] using widthE
  have no := nongrowing_prefix q K 3 [7,4,1] adm K3 mode image
  have source := seven_four_one_nongrowing_source _ no
  exact actual_three_twelve_small_impossible (k-1) K 0 e
    (by omega) (by decide) canE source

theorem actual196_fourteen_eight_three_selected_predecessor
    (k W p z : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hp : p<2) (hz : z<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,8+9*p,3+9*z]) :
    p=1 ∧ z=0 ∧ ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K=W ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 3=[7,8,11] := by
  have clock := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,canE,widthE,joinE⟩ :=
    ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have adm : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  have widthMax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have K4 : 4≤K := by omega
  have image := (image_three q K W d (by omega) joinE).trans hprefix
  have outer := congrArg (fun xs : List Nat => xs.getD 0 0) image
  change nextColumns q K 0=14 at outer
  have mode := forward_head_gt_ten_nongrowing q K adm (by omega)
  have KW : K=W := by simpa [nextWidth,mode] using widthE
  have no := nongrowing_prefix q K 3 [14,8+9*p,3+9*z] adm (by omega) mode image
  have source := fourteen_eight_three_nongrowing_family p z hp hz _ no
  have pOne : p=1 := by
    by_cases pZero : p=0
    · have zbits : z=0 ∨ z=1 := by omega
      rcases zbits with zZero | zOne
      · have boundary : wordPrefix q 3=[7,4,1] := by simpa [pZero,zZero] using source
        exact False.elim (actual196_seven_four_one_impossible (k-1) K e
          (by omega) canE boundary)
      · have excluded : wordPrefix q 3=[7,4,6] := by simpa [pZero,zOne] using source
        exact False.elim (actual_seven_four_small_impossible (k-1) K 6 e
          (by omega) (by decide) (by decide) canE excluded)
    · omega
  have zZero : z=0 := by
    by_cases zero : z=0
    · exact zero
    · have one : z=1 := by omega
      have excluded : wordPrefix q 3=[7,8,16] := by simpa [pOne,one] using source
      exact False.elim (actual_seven_eight_large_impossible (k-1) K 16 e
        (by omega) (by decide) canE excluded)
  have selected : wordPrefix q 3=[7,8,11] := by simpa [pOne,zZero] using source
  exact ⟨pOne,zZero,e,K,canE,adm,KW,widthE,joinE,mode,selected⟩

end P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection

#print axioms P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection.actual196_seven_four_one_impossible

#print axioms P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection.actual196_fourteen_eight_three_selected_predecessor
