import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent117P2641.Agent124FastPred

/-! Four exact inverse checks exclude one eleven-column prefix of a genuine
canonical orbit196 row with four available predecessors and width at least15.
All mathematical declarations are copied exactly from the preserved combined
candidate. The public selector is a forwarding interface only. No pending
same-y history module is imported. Strict compilation remains pending. -/
namespace Actual196BSecondNongrowingElevenAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_eleven (q : Nat → Nat) :
    wordPrefix q 11=[q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9,q 10] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem previous_eleven (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 12≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      L≤K+1 ∧ wordPrefix (columnSum e K) 11 ∈
        pred2 (wordPrefix (columnSum d L) 11) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hbound : L≤K+1 := by omega
  have hK : 11≤K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 11
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 11 =
      wordPrefix (columnSum d L) 11 := by
    rw [prefix_eleven,prefix_eleven,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega),
      hcols 4 (by omega),hcols 5 (by omega),
      hcols 6 (by omega),hcols 7 (by omega),
      hcols 8 (by omega),hcols 9 (by omega),
      hcols 10 (by omega)]
  rw [himage] at hactual
  exact ⟨e,K,he,hbound,longCompatible_mem_pred2 hactual⟩

def excludedWord : List Nat := [10,4,13,3,11,6,11,18,13,7,9]

private theorem checked_first :
    pred2 excludedWord=[[5,2,6,11,15,2,15,18,16,3,4]] := by
  decide +kernel

private theorem checked_second :
    pred2 [5,2,6,11,15,2,15,18,16,3,4]=[[2,11,2,15,17,0,17,18,17,11,1]] := by
  decide +kernel

private theorem checked_third :
    pred2 [2,11,2,15,17,0,17,18,17,11,1]=[[1,5,11,7,8,10,8,9,8,15,10]] := by
  decide +kernel

private theorem checked_fourth :
    pred2 [1,5,11,7,8,10,8,9,8,15,10]=[] := by
  decide +kernel

/-- Four genuine previous rows contradict the four exact inverse checks. -/
theorem actual_one_eleven_word_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4≤t) (hL : 15≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11=excludedWord) : False := by
  obtain ⟨e,K,he,hLK,he_mem⟩ :=
    previous_eleven t L d (by omega) (by omega) hd
  rw [hp,checked_first] at he_mem
  have he_prefix : wordPrefix (columnSum e K) 11=[5,2,6,11,15,2,15,18,16,3,4] :=
    List.eq_of_mem_singleton he_mem
  obtain ⟨f,J,hf,hKJ,hf_mem⟩ :=
    previous_eleven (t-1) K e (by omega) (by omega) he
  rw [he_prefix,checked_second] at hf_mem
  have hf_prefix : wordPrefix (columnSum f J) 11=[2,11,2,15,17,0,17,18,17,11,1] :=
    List.eq_of_mem_singleton hf_mem
  obtain ⟨g,I,hg,hJI,hg_mem⟩ :=
    previous_eleven ((t-1)-1) J f (by omega) (by omega) hf
  rw [hf_prefix,checked_third] at hg_mem
  have hg_prefix : wordPrefix (columnSum g I) 11=[1,5,11,7,8,10,8,9,8,15,10] :=
    List.eq_of_mem_singleton hg_mem
  obtain ⟨_h,_H,_hh,_hIH,hh_mem⟩ :=
    previous_eleven (((t-1)-1)-1) I g (by omega) (by omega) hg
  rw [hg_prefix,checked_fourth] at hh_mem
  exact List.not_mem_nil hh_mem

/-- Public forwarding interface for further exact eleven-column ancestry certificates. -/
theorem actual_previous_eleven_columns (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 12≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      L≤K+1 ∧ wordPrefix (columnSum e K) 11 ∈
        pred2 (wordPrefix (columnSum d L) 11) :=
  previous_eleven t L d ht hL hd

#print axioms actual_one_eleven_word_impossible

end Actual196BSecondNongrowingElevenAncestry
