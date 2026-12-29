import P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming

/-! SOURCE_ONLY_UNCOMPILED. Actual b=0 exclusion for the18,17 continuation.
Finite predecessor equations are transferred along the original numerical
orbit; every predecessor remains the actual canonical row at the prior time.
The18,9,1,9 word is distinct from the separately owned1,8,9,1 family. -/
namespace P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem room_of_end_mismatch
    (k W a b c z : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[a,b,c,z])
    (hne : a≠z) : 5≤W := by
  by_cases large : 5≤W
  · exact large
  · have ad := canonical_admissible _ _ _ hcanon
    have head := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
    have last := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
    change columnSum d W 0=a at head
    change columnSum d W 3=z at last
    have mirror := ad.2.2.2.1 0 (by omega)
    rw [show W-1-0=3 by omega,head,last] at mirror
    exact False.elim (hne mirror)

private theorem previous_four_candidates
    (k W a b c z : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[a,b,c,z]) :
    ∃ e K, Canonical (orbit 196 (k-1)) e K ∧ 4≤K ∧
      wordPrefix (columnSum e K) 4 ∈ prefixPredecessors [a,b,c,z] := by
  have clock := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,can,next,join⟩ := ZeroGapASecondActual.previous_columns k W d clock hcanon
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ can
  change nextWidth q K=W at next
  have maxWidth : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image := (image_four q K W d (by omega) join).trans hprefix
  have mem := actual_mem_prefixPredecessors q K 4 ad (by decide) (by omega)
  rw [image] at mem
  exact ⟨e,K,can,by omega,mem⟩

private theorem one_three_one_four_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[1,3,1,4]) : False := by
  have room := room_of_end_mismatch k W 1 3 1 4 d hW hcanon hprefix (by decide)
  obtain ⟨_e,_K,_can,_room,mem⟩ := previous_four_candidates k W 1 3 1 4 d room hcanon hprefix
  have computed : prefixPredecessors [1,3,1,4]=[] := by decide
  rw [computed] at mem
  cases mem

private theorem two_six_two_eight_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[2,6,2,8]) : False := by
  have room := room_of_end_mismatch k W 2 6 2 8 d hW hcanon hprefix (by decide)
  obtain ⟨e,K,can,wide,mem⟩ := previous_four_candidates k W 2 6 2 8 d room hcanon hprefix
  have computed : prefixPredecessors [2,6,2,8]=[[1,3,1,4]] := by decide
  have word : wordPrefix (columnSum e K) 4=[1,3,1,4] := by
    simpa only [computed,List.mem_singleton] using mem
  exact one_three_one_four_impossible (k-1) K e wide can word

private theorem four_twelve_four_seventeen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[4,12,4,17]) : False := by
  have room := room_of_end_mismatch k W 4 12 4 17 d hW hcanon hprefix (by decide)
  obtain ⟨e,K,can,wide,mem⟩ := previous_four_candidates k W 4 12 4 17 d room hcanon hprefix
  have computed : prefixPredecessors [4,12,4,17]=[[2,6,2,8]] := by decide
  have word : wordPrefix (columnSum e K) 4=[2,6,2,8] := by
    simpa only [computed,List.mem_singleton] using mem
  exact two_six_two_eight_impossible (k-1) K e wide can word

private theorem nine_four_ten_fourteen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[9,4,10,14]) : False := by
  have room := room_of_end_mismatch k W 9 4 10 14 d hW hcanon hprefix (by decide)
  obtain ⟨e,K,can,wide,mem⟩ := previous_four_candidates k W 9 4 10 14 d room hcanon hprefix
  have computed : prefixPredecessors [9,4,10,14]=[[4,12,4,17]] := by decide
  have word : wordPrefix (columnSum e K) 4=[4,12,4,17] := by
    simpa only [computed,List.mem_singleton] using mem
  exact four_twelve_four_seventeen_impossible (k-1) K e wide can word

private theorem eighteen_nine_one_nine_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[18,9,1,9]) : False := by
  have room := room_of_end_mismatch k W 18 9 1 9 d hW hcanon hprefix (by decide)
  obtain ⟨e,K,can,wide,mem⟩ := previous_four_candidates k W 18 9 1 9 d room hcanon hprefix
  have computed : prefixPredecessors [18,9,1,9]=[[9,4,10,14]] := by decide
  have word : wordPrefix (columnSum e K) 4=[9,4,10,14] := by
    simpa only [computed,List.mem_singleton] using mem
  exact nine_four_ten_fourteen_impossible (k-1) K e wide can word

private theorem one_three_eleven_small_impossible
    (k W c : Nat) (d : Nat → Nat) (hW : 4≤W) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[1,3,11,5+c]) : False := by
  have room := room_of_end_mismatch k W 1 3 11 (5+c) d hW hcanon hprefix (by omega)
  obtain ⟨_e,_K,_can,_room,mem⟩ := previous_four_candidates k W 1 3 11 (5+c) d room hcanon hprefix
  have computed : prefixPredecessors [1,3,11,5+c]=[] := by
    have bits : c=0 ∨ c=1 := by omega
    rcases bits with rfl | rfl <;> decide
  rw [computed] at mem
  cases mem

private theorem two_seven_two_high_impossible
    (k W c : Nat) (d : Nat → Nat) (hW : 4≤W) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[2,7,2,12+c]) : False := by
  have room := room_of_end_mismatch k W 2 7 2 (12+c) d hW hcanon hprefix (by omega)
  obtain ⟨e,K,can,wide,mem⟩ := previous_four_candidates k W 2 7 2 (12+c) d room hcanon hprefix
  have computed : prefixPredecessors [2,7,2,12+c]=[[1,3,11,5+c]] := by
    have bits : c=0 ∨ c=1 := by omega
    rcases bits with rfl | rfl <;> decide
  have word : wordPrefix (columnSum e K) 4=[1,3,11,5+c] := by
    simpa only [computed,List.mem_singleton] using mem
  exact one_three_eleven_small_impossible (k-1) K c e wide hc can word

private theorem four_fourteen_five_small_impossible
    (k W c : Nat) (d : Nat → Nat) (hW : 4≤W) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[4,14,5,5+2*c]) : False := by
  have room := room_of_end_mismatch k W 4 14 5 (5+2*c) d hW hcanon hprefix (by omega)
  obtain ⟨e,K,can,wide,mem⟩ := previous_four_candidates k W 4 14 5 (5+2*c) d room hcanon hprefix
  have computed : prefixPredecessors [4,14,5,5+2*c]=[[2,7,2,12+c]] := by
    have bits : c=0 ∨ c=1 := by omega
    rcases bits with rfl | rfl <;> decide
  have word : wordPrefix (columnSum e K) 4=[2,7,2,12+c] := by
    simpa only [computed,List.mem_singleton] using mem
  exact two_seven_two_high_impossible (k-1) K c e wide hc can word

theorem actual_nine_eight_eleven_small_impossible
    (k W c : Nat) (d : Nat → Nat) (hW : 4≤W) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[9,8,11,11+4*c]) : False := by
  have room := room_of_end_mismatch k W 9 8 11 (11+4*c) d hW hcanon hprefix (by omega)
  obtain ⟨e,K,can,wide,mem⟩ := previous_four_candidates k W 9 8 11 (11+4*c) d room hcanon hprefix
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl
  · have computed : prefixPredecessors [9,8,11,11]=[[4,14,5,5],[18,9,1,9]] := by decide
    change wordPrefix (columnSum e K) 4 ∈ prefixPredecessors [9,8,11,11] at mem
    rw [computed,List.mem_cons,List.mem_singleton] at mem
    rcases mem with low | high
    · exact four_fourteen_five_small_impossible (k-1) K 0 e wide (by decide) can low
    · exact eighteen_nine_one_nine_impossible (k-1) K e wide can high
  · have computed : prefixPredecessors [9,8,11,15]=[[4,14,5,7]] := by decide
    change wordPrefix (columnSum e K) 4 ∈ prefixPredecessors [9,8,11,15] at mem
    have word : wordPrefix (columnSum e K) 4=[4,14,5,7] := by
      simpa only [computed,List.mem_singleton] using mem
    exact four_fourteen_five_small_impossible (k-1) K 1 e wide (by decide) can word

theorem actual_eighteen_seventeen_three_impossible
    (k W c : Nat) (d : Nat → Nat) (hW : 5≤W) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[18,17,3,3+9*c]) : False := by
  obtain ⟨e,K,step,room,_notSeven,_small⟩ :=
    EighteenSeventeenIncoming.actual_eighteen_seventeen_incoming
      k W 0 c d hW (by decide) hc hcanon hprefix
  rcases step with ⟨can,width,_next,_join,_zero,_current,word,_rel⟩
  have sourceWord : wordPrefix (columnSum e K) 4=[9,8,11,11+4*c] := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.sub_zero] using word
  exact actual_nine_eight_eleven_small_impossible (k-1) K c e (by omega) hc can sourceWord

end P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion

#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion.actual_nine_eight_eleven_small_impossible
#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion.actual_eighteen_seventeen_three_impossible
