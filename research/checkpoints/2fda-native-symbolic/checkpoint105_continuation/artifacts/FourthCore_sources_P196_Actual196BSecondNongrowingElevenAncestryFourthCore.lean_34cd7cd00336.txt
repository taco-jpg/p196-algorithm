import P196.Actual196BSecondNongrowingElevenAncestryCore

/-! Fifteen exact saved inverse equations exclude a fourth eleven-column
prefix of a genuine canonical orbit196 row. Ten earlier query records are
reused and five previously missing leaf records are supplied separately.
The same actual predecessor is retained at every step. This generic module
does not import the pending thirteen-row history. Independent source review
and strict compilation remain pending. -/
namespace Actual196BSecondNongrowingElevenAncestryFourth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingElevenAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def fourthExcludedWord : List Nat := [10,4,4,12,11,6,2,9,4,7,9]

private theorem checked_00 :
    pred2 fourthExcludedWord=[[5,2,2,6,5,13,0,9,12,3,4],[5,2,2,6,5,13,0,14,11,13,4],[5,2,2,6,5,13,0,14,11,13,9]] := by
  decide +kernel

private theorem checked_01 :
    pred2 [5,2,2,6,5,13,0,9,12,3,4]=[[2,11,0,13,2,6,10,4,6,1,12],[2,11,0,13,2,6,10,9,5,11,11]] := by
  decide +kernel

private theorem checked_02 :
    pred2 [5,2,2,6,5,13,0,14,11,13,4]=[[2,11,0,13,2,6,10,6,15,16,1]] := by
  decide +kernel

private theorem checked_03 :
    pred2 [5,2,2,6,5,13,0,14,11,13,9]=[[2,11,0,13,2,6,10,6,15,16,4],[2,11,0,13,2,6,10,6,15,16,9]] := by
  decide +kernel

private theorem checked_04 :
    pred2 [2,11,0,13,2,6,10,4,6,1,12]=[[1,5,10,6,1,3,5,2,3,0,16]] := by
  decide +kernel

private theorem checked_05 :
    pred2 [2,11,0,13,2,6,10,9,5,11,11]=[[1,5,10,6,1,3,5,4,12,15,5]] := by
  decide +kernel

private theorem checked_06 :
    pred2 [2,11,0,13,2,6,10,6,15,16,1]=[[1,5,10,6,1,3,5,3,7,18,0]] := by
  decide +kernel

private theorem checked_07 :
    pred2 [2,11,0,13,2,6,10,6,15,16,4]=[[1,5,10,6,1,3,5,3,7,18,1]] := by
  decide +kernel

private theorem checked_08 :
    pred2 [2,11,0,13,2,6,10,6,15,16,9]=[[1,5,10,6,1,3,5,3,7,18,4],[1,5,10,6,1,3,5,3,7,18,9]] := by
  decide +kernel

private theorem checked_09 :
    pred2 [1,5,10,6,1,3,5,2,3,0,16]=[] := by
  decide +kernel

private theorem checked_10 :
    pred2 [1,5,10,6,1,3,5,4,12,15,5]=[] := by
  decide +kernel

private theorem checked_11 :
    pred2 [1,5,10,6,1,3,5,3,7,18,0]=[] := by
  decide +kernel

private theorem checked_12 :
    pred2 [1,5,10,6,1,3,5,3,7,18,1]=[] := by
  decide +kernel

private theorem checked_13 :
    pred2 [1,5,10,6,1,3,5,3,7,18,4]=[] := by
  decide +kernel

private theorem checked_14 :
    pred2 [1,5,10,6,1,3,5,3,7,18,9]=[] := by
  decide +kernel

private theorem node_14_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 1≤t) (hL : 12≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[1,5,10,6,1,3,5,3,7,18,9]) : False := by
  obtain ⟨_e,_K,_he,_hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_14] at he_mem
  exact List.not_mem_nil he_mem

private theorem node_13_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 1≤t) (hL : 12≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[1,5,10,6,1,3,5,3,7,18,4]) : False := by
  obtain ⟨_e,_K,_he,_hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_13] at he_mem
  exact List.not_mem_nil he_mem

private theorem node_12_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 1≤t) (hL : 12≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[1,5,10,6,1,3,5,3,7,18,1]) : False := by
  obtain ⟨_e,_K,_he,_hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_12] at he_mem
  exact List.not_mem_nil he_mem

private theorem node_11_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 1≤t) (hL : 12≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[1,5,10,6,1,3,5,3,7,18,0]) : False := by
  obtain ⟨_e,_K,_he,_hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_11] at he_mem
  exact List.not_mem_nil he_mem

private theorem node_10_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 1≤t) (hL : 12≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[1,5,10,6,1,3,5,4,12,15,5]) : False := by
  obtain ⟨_e,_K,_he,_hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_10] at he_mem
  exact List.not_mem_nil he_mem

private theorem node_09_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 1≤t) (hL : 12≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[1,5,10,6,1,3,5,2,3,0,16]) : False := by
  obtain ⟨_e,_K,_he,_hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_09] at he_mem
  exact List.not_mem_nil he_mem

private theorem node_08_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2≤t) (hL : 13≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[2,11,0,13,2,6,10,6,15,16,9]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_08] at he_mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he_mem
  rcases he_mem with h0 | h1
  · exact node_13_impossible (t-1) K e (by omega) (by omega) he h0
  · exact node_14_impossible (t-1) K e (by omega) (by omega) he h1

private theorem node_07_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2≤t) (hL : 13≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[2,11,0,13,2,6,10,6,15,16,4]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_07] at he_mem
  exact node_12_impossible (t-1) K e (by omega) (by omega) he
    (List.eq_of_mem_singleton he_mem)

private theorem node_06_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2≤t) (hL : 13≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[2,11,0,13,2,6,10,6,15,16,1]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_06] at he_mem
  exact node_11_impossible (t-1) K e (by omega) (by omega) he
    (List.eq_of_mem_singleton he_mem)

private theorem node_05_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2≤t) (hL : 13≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[2,11,0,13,2,6,10,9,5,11,11]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_05] at he_mem
  exact node_10_impossible (t-1) K e (by omega) (by omega) he
    (List.eq_of_mem_singleton he_mem)

private theorem node_04_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2≤t) (hL : 13≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[2,11,0,13,2,6,10,4,6,1,12]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_04] at he_mem
  exact node_09_impossible (t-1) K e (by omega) (by omega) he
    (List.eq_of_mem_singleton he_mem)

private theorem node_03_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 14≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[5,2,2,6,5,13,0,14,11,13,9]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_03] at he_mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he_mem
  rcases he_mem with h0 | h1
  · exact node_07_impossible (t-1) K e (by omega) (by omega) he h0
  · exact node_08_impossible (t-1) K e (by omega) (by omega) he h1

private theorem node_02_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 14≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[5,2,2,6,5,13,0,14,11,13,4]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_02] at he_mem
  exact node_06_impossible (t-1) K e (by omega) (by omega) he
    (List.eq_of_mem_singleton he_mem)

private theorem node_01_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 14≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=[5,2,2,6,5,13,0,9,12,3,4]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_01] at he_mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he_mem
  rcases he_mem with h0 | h1
  · exact node_04_impossible (t-1) K e (by omega) (by omega) he h0
  · exact node_05_impossible (t-1) K e (by omega) (by omega) he h1

/-- Four genuine predecessor steps contradict every branch of the saved inverse tree. -/
theorem actual_fourth_eleven_word_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4≤t) (hL : 15≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=fourthExcludedWord) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_00] at he_mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he_mem
  rcases he_mem with h0 | h1 | h2
  · exact node_01_impossible (t-1) K e (by omega) (by omega) he h0
  · exact node_02_impossible (t-1) K e (by omega) (by omega) he h1
  · exact node_03_impossible (t-1) K e (by omega) (by omega) he h2

#print axioms actual_fourth_eleven_word_impossible

end Actual196BSecondNongrowingElevenAncestryFourth
