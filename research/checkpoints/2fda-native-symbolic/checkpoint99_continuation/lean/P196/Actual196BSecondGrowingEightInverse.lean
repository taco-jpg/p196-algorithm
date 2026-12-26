import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent117P2641.Agent124FastPred

/-!
# Three genuine predecessors for seventeen eight-column words

The seventeen bad words come from the saved correlated growing-eight
history. This module only proves their actual-orbit inverse obstruction.
It does not construct that history or infer its occurrence.

The accepted full-column predecessor route is specialized to length8.
Canonical rows, actual times and the width loss of at most one are kept
at each of three steps. The union lists and their three closed kernel
certificates encode the saved inverse chains. No W3 or first-hit premise
is used. Independent source review and strict compilation remain pending.
-/
namespace Actual196BSecondGrowingEightInverse
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_eight (q : Nat → Nat) :
    wordPrefix q 8=[q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem previous_eight (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 9≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      L≤K+1 ∧ wordPrefix (columnSum e K) 8 ∈
        pred2 (wordPrefix (columnSum d L) 8) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hbound : L≤K+1 := by omega
  have hK : 8≤K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 8
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 8 =
      wordPrefix (columnSum d L) 8 := by
    rw [prefix_eight,prefix_eight,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega),
      hcols 4 (by omega),hcols 5 (by omega),
      hcols 6 (by omega),hcols 7 (by omega)]
  rw [himage] at hactual
  exact ⟨e,K,he,hbound,longCompatible_mem_pred2 hactual⟩

def badWords : List (List Nat) :=
  [[5,14,3,13,1,9,9,18],
   [5,14,3,13,1,9,14,18],
   [5,14,3,13,1,9,17,1],
   [5,14,3,13,1,9,17,5],
   [5,14,3,13,1,9,18,9],
   [5,14,3,13,1,9,18,14],
   [5,14,3,13,1,14,14,8],
   [5,14,3,13,1,14,16,11],
   [5,14,3,13,1,14,16,15],
   [5,14,3,13,1,14,18,4],
   [5,14,3,13,1,14,18,9],
   [5,14,3,17,11,14,4,8],
   [5,14,3,17,11,14,6,11],
   [5,14,3,17,11,14,6,16],
   [5,14,3,17,11,14,8,0],
   [5,14,3,17,11,14,8,4],
   [5,14,3,17,11,14,9,8]]

def firstWords : List (List Nat) :=
  [[2,17,1,6,10,14,4,9],
   [2,17,1,6,10,14,8,0],
   [2,17,1,6,10,14,8,2],
   [2,17,1,6,10,14,8,9],
   [2,17,1,6,10,14,8,14],
   [2,17,1,6,10,14,8,17],
   [2,17,1,6,10,14,9,8],
   [2,17,1,6,10,16,16,13],
   [2,17,1,6,10,16,17,15],
   [2,17,1,6,10,16,17,17],
   [2,17,1,6,10,16,18,11],
   [2,17,1,6,10,16,18,14],
   [2,17,1,8,15,16,11,13],
   [2,17,1,8,15,16,12,15],
   [2,17,1,8,15,16,12,17],
   [2,17,1,8,15,16,13,9],
   [2,17,1,8,15,16,13,11],
   [2,17,1,8,15,16,14,3]]

def secondWords : List (List Nat) :=
  [[1,8,10,12,14,16,11,14],
   [1,8,10,12,14,16,13,9],
   [1,8,10,12,14,16,13,10],
   [1,8,10,12,14,16,13,14],
   [1,8,10,12,14,16,13,16],
   [1,8,10,12,14,16,13,18],
   [1,8,10,12,14,16,14,3],
   [1,8,10,12,14,17,17,16],
   [1,8,10,12,14,17,18,7],
   [1,8,10,12,14,17,18,8],
   [1,8,10,12,14,17,18,15],
   [1,8,10,12,14,17,18,16],
   [1,8,10,13,17,7,15,16],
   [1,8,10,13,17,7,16,7],
   [1,8,10,13,17,7,16,8],
   [1,8,10,13,17,7,16,14],
   [1,8,10,13,17,7,16,15],
   [1,8,10,13,17,7,17,1]]

private theorem checked_first :
    badWords.all (fun w => (pred2 w).all
      (fun v => decide (v∈firstWords)))=true := by
  decide +kernel

private theorem checked_second :
    firstWords.all (fun w => (pred2 w).all
      (fun v => decide (v∈secondWords)))=true := by
  decide +kernel

private theorem checked_dead :
    secondWords.all (fun w => decide (pred2 w=[]))=true := by
  decide +kernel

/-- The same supplied actual row cannot have any of these seventeen prefixes. -/
theorem actual_bad_eight_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 11≤L) (hd : Canonical (orbit 196 t) d L)
    (hbad : wordPrefix (columnSum d L) 8∈badWords) : False := by
  obtain ⟨e,K,he,hLK,hemem⟩ := previous_eight t L d (by omega) (by omega) hd
  have hfirst := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_first) _ hbad)) _ hemem)
  obtain ⟨r,R,hr,hKR,hrmem⟩ :=
    previous_eight (t-1) K e (by omega) (by omega) he
  rw [show (t-1)-1=t-2 by omega] at hr
  have hsecond := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_second) _ hfirst)) _ hrmem)
  obtain ⟨u,U,_hu,_hRU,humem⟩ :=
    previous_eight (t-2) R r (by omega) (by omega) hr
  have hnil := of_decide_eq_true
    ((List.all_eq_true.mp checked_dead) _ hsecond)
  simpa only [hnil,List.not_mem_nil] using humem

#print axioms actual_bad_eight_impossible

end Actual196BSecondGrowingEightInverse
