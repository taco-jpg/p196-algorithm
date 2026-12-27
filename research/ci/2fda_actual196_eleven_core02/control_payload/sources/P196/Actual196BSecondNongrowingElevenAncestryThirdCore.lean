import P196.Actual196BSecondNongrowingElevenAncestryCore

/-! Seven saved exact inverse tables exclude a third eleven-column prefix
of a genuine canonical orbit196 row. The same actual predecessor is retained
at every branch. Only the shared canonical selector is imported.
Independent source review and strict compilation remain pending. -/
namespace Actual196BSecondNongrowingElevenAncestryThird

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingElevenAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def thirdExcludedWord : List Nat := [10,13,4,12,11,15,11,18,13,7,9]

private theorem checked_root :
    pred2 thirdExcludedWord=[[5,6,12,5,15,17,5,9,6,13,14]] := by
  decide +kernel

private theorem checked_second :
    pred2 [5,6,12,5,15,17,5,9,6,13,14]=[[2,13,5,12,17,8,2,9,13,6,7],[2,13,5,12,17,8,2,14,12,16,6]] := by
  decide +kernel

private theorem checked_left :
    pred2 [2,13,5,12,17,8,2,9,13,6,7]=[[1,6,12,15,18,3,11,4,6,13,3],[1,6,12,15,18,3,11,9,6,3,3]] := by
  decide +kernel

private theorem checked_left_first_empty :
    pred2 [1,6,12,15,18,3,11,4,6,13,3]=[] := by
  decide +kernel

private theorem checked_left_second_empty :
    pred2 [1,6,12,15,18,3,11,9,6,3,3]=[] := by
  decide +kernel

private theorem checked_right :
    pred2 [2,13,5,12,17,8,2,14,12,16,6]=[[1,6,12,15,18,3,11,6,16,7,13]] := by
  decide +kernel

private theorem checked_right_empty :
    pred2 [1,6,12,15,18,3,11,6,16,7,13]=[] := by
  decide +kernel

private theorem empty_eleven_impossible
    (t L : Nat) (d : Nat → Nat) (w : List Nat)
    (ht : 0<t) (hL : 12≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=w)
    (hempty : pred2 w=[]) : False := by
  obtain ⟨_e,_K,_he,_hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d ht hL hd
  rw [hp,hempty] at he_mem
  cases he_mem

/-- Four actual predecessors exhaust the complete seven-node inverse tree. -/
theorem actual_third_eleven_word_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4≤t) (hL : 15≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=thirdExcludedWord) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_root] at he_mem
  have he_prefix : wordPrefix (columnSum e K) 11=[5,6,12,5,15,17,5,9,6,13,14] :=
    List.eq_of_mem_singleton he_mem
  obtain ⟨f,J,hf,hKJ,hf_mem⟩ :=
    actual_previous_eleven_columns (t-1) K e (by omega) (by omega) he
  rw [he_prefix,checked_second] at hf_mem
  have hf_cases :
      wordPrefix (columnSum f J) 11=[2,13,5,12,17,8,2,9,13,6,7] ∨
      wordPrefix (columnSum f J) 11=[2,13,5,12,17,8,2,14,12,16,6] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hf_mem
  rcases hf_cases with hleft | hright
  · obtain ⟨g,I,hg,hJI,hg_mem⟩ :=
      actual_previous_eleven_columns ((t-1)-1) J f (by omega) (by omega) hf
    rw [hleft,checked_left] at hg_mem
    have hg_cases :
        wordPrefix (columnSum g I) 11=[1,6,12,15,18,3,11,4,6,13,3] ∨
        wordPrefix (columnSum g I) 11=[1,6,12,15,18,3,11,9,6,3,3] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using hg_mem
    rcases hg_cases with hfirst | hsecond
    · exact empty_eleven_impossible (((t-1)-1)-1) I g
        [1,6,12,15,18,3,11,4,6,13,3] (by omega) (by omega) hg hfirst
        checked_left_first_empty
    · exact empty_eleven_impossible (((t-1)-1)-1) I g
        [1,6,12,15,18,3,11,9,6,3,3] (by omega) (by omega) hg hsecond
        checked_left_second_empty
  · obtain ⟨g,I,hg,hJI,hg_mem⟩ :=
      actual_previous_eleven_columns ((t-1)-1) J f (by omega) (by omega) hf
    rw [hright,checked_right] at hg_mem
    have hg_prefix : wordPrefix (columnSum g I) 11=[1,6,12,15,18,3,11,6,16,7,13] :=
      List.eq_of_mem_singleton hg_mem
    exact empty_eleven_impossible (((t-1)-1)-1) I g
      [1,6,12,15,18,3,11,6,16,7,13] (by omega) (by omega) hg hg_prefix
      checked_right_empty

#print axioms actual_third_eleven_word_impossible

end Actual196BSecondNongrowingElevenAncestryThird
