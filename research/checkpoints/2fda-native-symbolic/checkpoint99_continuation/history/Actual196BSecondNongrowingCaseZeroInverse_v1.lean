import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent117P2641.Agent124FastPred

/-!
Three genuine predecessors exclude62 nine-column prefixes from the saved
second nongrowing case with older growing [10,4,4]. The338 surviving
oldest prefixes remain explicit DATA; none is asserted to occur in196.
The proof schema is an exact attributed adaptation of the three-other-case
Actual196BSecondNongrowingCaseZeroInverse source b98bd8fb. Only the three
closed finite word lists and module name change. Same actual times and
width bounds are retained. Independent review and strict compilation pending.
-/
namespace Actual196BSecondNongrowingCaseZeroInverse
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_nine (q : Nat → Nat) :
    wordPrefix q 9=[q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem previous_nine (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 10≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      L≤K+1 ∧ wordPrefix (columnSum e K) 9 ∈
        pred2 (wordPrefix (columnSum d L) 9) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hbound : L≤K+1 := by omega
  have hK : 9≤K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 9
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 9 =
      wordPrefix (columnSum d L) 9 := by
    rw [prefix_nine,prefix_nine,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega),
      hcols 4 (by omega),hcols 5 (by omega),
      hcols 6 (by omega),hcols 7 (by omega),
      hcols 8 (by omega)]
  rw [himage] at hactual
  exact ⟨e,K,he,hbound,longCompatible_mem_pred2 hactual⟩

def badWords : List (List Nat) :=
  [[10,4,4,3,2,15,2,4,1],[10,4,4,3,2,15,2,4,2],[10,4,4,3,2,15,2,4,10],[10,4,4,3,2,15,2,4,11],[10,4,4,3,2,15,2,13,1],[10,4,4,3,2,15,2,13,2],[10,4,4,3,2,15,2,13,10],[10,4,4,3,2,15,2,13,11],[10,4,4,3,2,15,2,8,1],[10,4,4,3,2,15,2,8,2],[10,4,4,3,2,15,2,8,3],[10,4,4,3,2,15,2,8,10],[10,4,4,3,2,15,2,8,11],[10,4,4,3,2,15,2,8,12],[10,4,4,3,2,15,2,9,3],[10,4,4,3,2,15,2,9,4],[10,4,4,3,2,15,2,17,1],[10,4,4,3,2,15,2,17,2],[10,4,4,3,2,15,2,17,3],[10,4,4,3,2,15,2,17,10],[10,4,4,3,2,15,2,17,11],[10,4,4,3,2,15,2,17,12],[10,4,4,3,2,15,2,18,3],[10,4,4,3,2,15,2,18,4],[10,4,4,3,2,15,2,18,12],[10,4,4,3,2,15,2,18,13],[10,4,4,3,2,15,11,4,1],[10,4,4,3,2,15,11,4,2],[10,4,4,3,2,15,11,13,1],[10,4,4,3,2,15,11,13,2],[10,4,4,3,2,15,11,13,10],[10,4,4,3,2,15,11,13,11],[10,4,4,3,2,15,11,8,1],[10,4,4,3,2,15,11,8,2],[10,4,4,3,2,15,11,17,1],[10,4,4,3,2,15,11,17,2],[10,4,4,3,2,15,11,17,3],[10,4,4,3,2,15,11,17,10],[10,4,4,3,2,15,11,17,11],[10,4,4,3,2,15,11,17,12],[10,4,4,3,2,15,11,18,3],[10,4,4,3,2,15,11,18,4],[10,4,4,3,2,15,11,18,12],[10,4,4,3,2,15,11,18,13],[10,4,4,3,11,15,2,8,1],[10,4,4,3,11,15,2,8,2],[10,4,4,3,11,15,2,8,3],[10,4,4,3,11,15,2,18,3],[10,4,4,3,11,15,2,18,4],[10,4,4,3,11,15,2,18,12],[10,4,4,3,11,15,2,18,13],[10,4,4,3,11,15,11,4,1],[10,4,4,3,11,15,11,4,2],[10,4,4,3,11,15,11,8,1],[10,4,4,12,2,6,11,18,3],[10,4,4,12,2,6,11,18,4],[10,4,4,12,2,6,11,18,12],[10,4,4,12,2,6,11,18,13],[10,4,4,12,11,6,2,18,3],[10,4,4,12,11,6,2,18,4],[10,4,4,12,11,6,2,18,12],[10,4,4,12,11,6,2,18,13]]

def firstWords : List (List Nat) :=
  [[5,2,2,1,11,7,1,2,0],[5,2,2,1,11,7,1,2,1],[5,2,2,1,11,7,1,2,5],[5,2,2,1,11,7,1,6,10],[5,2,2,1,11,7,1,6,11],[5,2,2,1,11,7,1,6,15],[5,2,2,1,11,7,1,4,0],[5,2,2,1,11,7,1,4,1],[5,2,2,1,11,7,1,4,5],[5,2,2,1,11,7,1,4,6],[5,2,2,1,11,7,1,4,11],[5,2,2,1,11,7,1,4,12],[5,2,2,1,11,7,1,8,10],[5,2,2,1,11,7,1,8,11],[5,2,2,1,11,7,1,8,15],[5,2,2,1,11,7,1,8,16],[5,2,2,1,11,7,1,9,1],[5,2,2,1,11,7,1,9,2],[5,2,2,1,11,7,1,9,6],[5,2,2,1,11,7,5,12,0],[5,2,2,1,11,7,5,16,10],[5,2,2,1,11,7,5,16,14],[5,2,2,1,11,7,5,16,15],[5,2,2,1,11,7,5,14,0],[5,2,2,1,11,7,5,18,10],[5,2,2,1,11,7,5,18,11],[5,2,2,1,11,7,5,18,14],[5,2,2,1,11,7,5,18,15],[5,2,2,1,15,17,0,14,0],[5,2,2,1,15,17,0,14,1],[5,2,2,1,15,17,5,2,0],[5,2,2,1,15,17,5,2,1],[5,2,2,1,15,17,5,4,0]]

def secondWords : List (List Nat) :=
  [[2,11,0,10,15,3,0,11,0],[2,11,0,10,15,3,0,11,2],[2,11,0,10,15,3,0,13,4],[2,11,0,10,15,3,0,13,5],[2,11,0,10,15,3,0,13,7],[2,11,0,10,15,3,0,12,0],[2,11,0,10,15,3,0,12,2],[2,11,0,10,15,3,0,12,5],[2,11,0,10,15,3,0,14,4],[2,11,0,10,15,3,0,14,5],[2,11,0,10,15,3,0,14,7],[2,11,0,10,15,3,0,9,10],[2,11,0,10,15,3,0,14,10],[2,11,0,10,15,3,0,9,11],[2,11,0,10,15,3,0,9,13],[2,11,0,10,15,3,0,14,12],[2,11,0,10,15,3,2,18,4],[2,11,0,10,15,3,2,18,6],[2,11,0,10,15,3,2,18,7],[2,11,0,10,17,8,0,7,0],[2,11,0,10,17,8,2,11,0]]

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

/-- The same supplied actual row cannot have any of the 62 listed prefixes. -/
theorem actual_bad_nine_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 12≤L) (hd : Canonical (orbit 196 t) d L)
    (hbad : wordPrefix (columnSum d L) 9∈badWords) : False := by
  obtain ⟨e,K,he,hLK,hemem⟩ := previous_nine t L d (by omega) (by omega) hd
  have hfirst := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_first) _ hbad)) _ hemem)
  obtain ⟨r,R,hr,hKR,hrmem⟩ :=
    previous_nine (t-1) K e (by omega) (by omega) he
  rw [show (t-1)-1=t-2 by omega] at hr
  have hsecond := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_second) _ hfirst)) _ hrmem)
  obtain ⟨u,U,_hu,_hRU,humem⟩ :=
    previous_nine (t-2) R r (by omega) (by omega) hr
  have hnil := of_decide_eq_true
    ((List.all_eq_true.mp checked_dead) _ hsecond)
  simpa only [hnil,List.not_mem_nil] using humem

/-- Width and age specialization for the retained thirteenth predecessor. -/
theorem late_oldest_bad_nine_impossible
    (t L K : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hL : 16≤L) (hwidth : K+4=L)
    (hd : Canonical (orbit 196 (t-13)) d K)
    (hbad : wordPrefix (columnSum d K) 9∈badWords) : False := by
  exact actual_bad_nine_impossible (t-13) K d (by omega) (by omega) hd hbad

#print axioms actual_bad_nine_impossible
#print axioms late_oldest_bad_nine_impossible

end Actual196BSecondNongrowingCaseZeroInverse
