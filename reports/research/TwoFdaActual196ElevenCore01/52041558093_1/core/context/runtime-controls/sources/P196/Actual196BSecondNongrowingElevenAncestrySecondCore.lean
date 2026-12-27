import P196.Actual196BSecondNongrowingElevenAncestryCore

/-! Seven exact inverse tables exclude a second eleven-column prefix of a
genuine canonical orbit196 row. The two first-predecessor alternatives each
have an empty three-step ancestry. The shared Core supplies the exact
canonical selector. No pending thirteen-row history is imported here.
Independent review and strict compilation remain pending. -/
namespace Actual196BSecondNongrowingElevenAncestrySecond

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingElevenAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def secondExcludedWord : List Nat := [10,4,13,3,11,6,11,18,4,7,9]

private theorem checked_root :
    pred2 secondExcludedWord=[[5,2,6,11,15,2,15,18,11,13,4],[5,2,6,11,15,2,15,18,11,13,9]] := by
  decide +kernel

private theorem checked_left_first :
    pred2 [5,2,6,11,15,2,15,18,11,13,4]=[[2,11,2,15,17,0,17,18,15,6,2]] := by
  decide +kernel

private theorem checked_left_second :
    pred2 [2,11,2,15,17,0,17,18,15,6,2]=[[1,5,11,7,8,10,8,9,7,13,0]] := by
  decide +kernel

private theorem checked_left_empty :
    pred2 [1,5,11,7,8,10,8,9,7,13,0]=[] := by
  decide +kernel

private theorem checked_right_first :
    pred2 [5,2,6,11,15,2,15,18,11,13,9]=[[2,11,2,15,17,0,17,18,15,6,4]] := by
  decide +kernel

private theorem checked_right_second :
    pred2 [2,11,2,15,17,0,17,18,15,6,4]=[[1,5,11,7,8,10,8,9,7,13,1]] := by
  decide +kernel

private theorem checked_right_empty :
    pred2 [1,5,11,7,8,10,8,9,7,13,1]=[] := by
  decide +kernel

private theorem last_three_impossible
    (t L : Nat) (d : Nat → Nat) (a b c : List Nat)
    (ht : 3≤t) (hL : 14≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=a)
    (hfirst : pred2 a=[b]) (hsecond : pred2 b=[c])
    (hempty : pred2 c=[]) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,hfirst] at he_mem
  have he_prefix : wordPrefix (columnSum e K) 11=b :=
    List.eq_of_mem_singleton he_mem
  obtain ⟨f,J,hf,hKJ,hf_mem⟩ :=
    actual_previous_eleven_columns (t-1) K e (by omega) (by omega) he
  rw [he_prefix,hsecond] at hf_mem
  have hf_prefix : wordPrefix (columnSum f J) 11=c :=
    List.eq_of_mem_singleton hf_mem
  obtain ⟨_g,_I,_hg,_hJI,hg_mem⟩ :=
    actual_previous_eleven_columns ((t-1)-1) J f (by omega) (by omega) hf
  rw [hf_prefix,hempty] at hg_mem
  exact List.not_mem_nil hg_mem

/-- Both forced branches of the same first predecessor end in an empty inverse. -/
theorem actual_second_eleven_word_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4≤t) (hL : 15≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=secondExcludedWord) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    actual_previous_eleven_columns t L d (by omega) (by omega) hd
  rw [hp,checked_root] at he_mem
  have hcases :
      wordPrefix (columnSum e K) 11=[5,2,6,11,15,2,15,18,11,13,4] ∨
      wordPrefix (columnSum e K) 11=[5,2,6,11,15,2,15,18,11,13,9] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using he_mem
  rcases hcases with hleft | hright
  · exact last_three_impossible (t-1) K e
      [5,2,6,11,15,2,15,18,11,13,4] [2,11,2,15,17,0,17,18,15,6,2] [1,5,11,7,8,10,8,9,7,13,0]
      (by omega) (by omega) he hleft
      checked_left_first checked_left_second checked_left_empty
  · exact last_three_impossible (t-1) K e
      [5,2,6,11,15,2,15,18,11,13,9] [2,11,2,15,17,0,17,18,15,6,4] [1,5,11,7,8,10,8,9,7,13,1]
      (by omega) (by omega) he hright
      checked_right_first checked_right_second checked_right_empty

#print axioms actual_second_eleven_word_impossible

end Actual196BSecondNongrowingElevenAncestrySecond
