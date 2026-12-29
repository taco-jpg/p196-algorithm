import P196.Actual196NongrowthAdjacency.ElevenSevenThreeExclusion

/-! SOURCE_ONLY_UNCOMPILED. Required incoming choices of the SAME1889 row.
The exceptional growing head10 boundary is retained explicitly. -/
namespace P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem previous_three_candidates
    (k W u v w : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[u,v,w]) :
    ∃ e K, Canonical (orbit 196 (k-1)) e K ∧ W≤K+1 ∧
      wordPrefix (columnSum e K) 3 ∈ prefixPredecessors [u,v,w] := by
  have clock := actual_width_four_positive k W d hW hcanon
  obtain ⟨e,K,can,next,join⟩ := ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ can
  change nextWidth q K=W at next
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image := (image_three q K W d (by omega) join).trans hprefix
  have mem := actual_mem_prefixPredecessors q K 3 ad (by decide) (by omega)
  rw [image] at mem
  exact ⟨e,K,can,by omega,mem⟩

private theorem actual_one_five_eighteen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[1,5,18]) : False := by
  obtain ⟨_e,_K,_can,_room,mem⟩ := previous_three_candidates
    k W 1 5 18 d hW hcanon hprefix
  have computed : prefixPredecessors [1,5,18]=[] := by decide
  rw [computed] at mem
  simpa using mem

private theorem actual_two_eleven_seventeen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[2,11,17]) : False := by
  obtain ⟨e,K,can,room,mem⟩ := previous_three_candidates
    k W 2 11 17 d (by omega) hcanon hprefix
  have computed : prefixPredecessors [2,11,17]=[[1,5,18],[11,18,8],[11,18,17]] := by decide
  have casesWord : wordPrefix (columnSum e K) 3=[1,5,18] ∨
      wordPrefix (columnSum e K) 3=[11,18,8] ∨
      wordPrefix (columnSum e K) 3=[11,18,17] := by simpa [computed] using mem
  have dead : ∀ v, wordPrefix (columnSum e K) 3=[11,18,v] → False := by
    intro v word
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
    change columnSum e K 0=11 at h0
    change columnSum e K 1=18 at h1
    have two : wordPrefix (columnSum e K) 2=[11,18] := by
      rw [Actual196FourteenSourceNineReturnSlice.prefix_two,h0,h1]
    exact Actual196FourteenSourceNineReturnSlice.actual_eleven_eighteen_impossible
      (k-1) K e (by omega) can two
  rcases casesWord with low | first | second
  · exact actual_one_five_eighteen_impossible (k-1) K e (by omega) can low
  · exact dead 8 first
  · exact dead 17 second

theorem actual196_five_three_fifteen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[5,3,15]) : False := by
  have six : 6≤W := by
    by_cases large : 6≤W
    · exact large
    · have five : W=5 := by omega
      have center := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
      change columnSum d W 2=15 at center
      simp only [columnSum,reflected,five,Nat.reduceSub] at center
      omega
  obtain ⟨e,K,can,room,mem⟩ := previous_three_candidates
    k W 5 3 15 d (by omega) hcanon hprefix
  have computed : prefixPredecessors [5,3,15]=[[2,11,17]] := by decide
  have word : wordPrefix (columnSum e K) 3=[2,11,17] := by simpa [computed] using mem
  exact actual_two_eleven_seventeen_impossible (k-1) K e (by omega) can word


theorem actual196_ten_seven_one_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,7,1]) : False := by
  obtain ⟨e,K,can,room,mem⟩ := previous_three_candidates
    k W 10 7 1 d (by omega) hcanon hprefix
  have computed : prefixPredecessors [10,7,1]=[[5,3,10]] := by decide
  have word : wordPrefix (columnSum e K) 3=[5,3,10] := by simpa [computed] using mem
  exact Actual196FourteenSourceNineReturnSlice.actual_five_three_ten_impossible
    (k-1) K e (by omega) can word

theorem actual196_ten_sixteen_one_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,16,1]) : False := by
  obtain ⟨e,K,can,room,mem⟩ := previous_three_candidates
    k W 10 16 1 d (by omega) hcanon hprefix
  have computed : prefixPredecessors [10,16,1]=[[5,8,0]] := by decide
  have word : wordPrefix (columnSum e K) 3=[5,8,0] := by simpa [computed] using mem
  exact Actual196FourteenSourceNineReturnSlice.actual_five_eight_zero_impossible
    (k-1) K e (by omega) can word

theorem actual196_ten_seven_ten_growing_history
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,7,10]) :
    ∃ (e : Nat → Nat) (K b : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 5≤K ∧ b<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[9,17,2+9*b] ∧
      OverflowTail [7,10] (segment (columnSum e K) 1 2) 9 0 1 := by
  have clock := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,next,join⟩ := ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ can
  change nextWidth q K=W at next
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 5≤K := by omega
  have image := (image_three q K W d (by omega) join).trans hprefix
  have one : DecimalDigits.carry q K=1 := by
    by_cases flat : DecimalDigits.carry q K=0
    · have rel := nongrowing_prefix q K 3 [10,7,10] ad (by omega) flat image
      have computed : noOverflowPred [10,7,10] 0 0=[[5,3,15]] := by decide
      have mem := rel.mem_noOverflowPred
      have word : wordPrefix q 3=[5,3,15] := by simpa [computed] using mem
      exact False.elim (actual196_five_three_fifteen_impossible (k-1) K e room can word)
    · have bound := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      omega
  have width : K+1=W := by simpa [nextWidth,one] using next
  obtain ⟨head,tail⟩ := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame 10 [7,10] q K ad
    (by change 3≤K; omega) one image
  have h0 : q 0=9 := by simpa [overflowFirst] using head
  have rel : OverflowTail [7,10] (segment q 1 2) 9 0 1 := by
    simpa [overflowFirst,SevenColumn.carry] using tail
  have computed : overflowTailPred [7,10] 9 0 1=[[17,2],[17,11]] := by decide
  have mem := rel.mem_overflowTailPred
  have casesWord : segment q 1 2=[17,2] ∨ segment q 1 2=[17,11] := by
    simpa [computed] using mem
  have shaped : ∃ b, b<2 ∧ wordPrefix q 3=[9,17,2+9*b] := by
    rcases casesWord with low | high
    · refine ⟨0,by decide,?_⟩
      change q 0::segment q 1 2=[9,17,2+9*0]
      rw [h0,low]
    · refine ⟨1,by decide,?_⟩
      change q 0::segment q 1 2=[9,17,2+9*1]
      rw [h0,high]
  obtain ⟨b,hb,word⟩ := shaped
  exact ⟨e,K,b,can,ad,width,room,hb,next,join,one,word,rel⟩

end P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection

#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_five_three_fifteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_ten_seven_one_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_ten_sixteen_one_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenSevenTenGrowingSelection.actual196_ten_seven_ten_growing_history
