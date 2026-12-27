import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent117P2641.Agent124FastPred

/-!
A three-predecessor obstruction for the fourth coefficient of the
actual [5,14,8] row. Both forbidden four-column words have singleton
first and second inverse catalogues and an empty third catalogue.
The age and width bounds are explicit. No W3 or first-hit premise
is used. This source awaits strict compilation and independent review.
-/
namespace Actual196BSecondGrowingSeventeenInverse
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4=[q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem previous_four (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 5≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      L≤K+1 ∧ wordPrefix (columnSum e K) 4 ∈
        pred2 (wordPrefix (columnSum d L) 4) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hbound : L≤K+1 := by omega
  have hK : 4≤K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 4
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 4 =
      wordPrefix (columnSum d L) 4 := by
    rw [prefix_four,prefix_four,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega)]
  rw [himage] at hactual
  exact ⟨e,K,he,hbound,longCompatible_mem_pred2 hactual⟩

private def badWords : List (List Nat) :=
  [[5,14,8,3],[5,14,8,7]]

private def firstWords : List (List Nat) :=
  [[2,17,3,11],[2,17,3,13]]

private def secondWords : List (List Nat) :=
  [[1,8,11,15],[1,8,11,16]]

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

private theorem actual_bad_fourth_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hbad : wordPrefix (columnSum d L) 4∈badWords) : False := by
  obtain ⟨e,K,he,hLK,hemem⟩ := previous_four t L d (by omega) (by omega) hd
  have hfirst := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_first) _ hbad)) _ hemem)
  obtain ⟨r,R,hr,hKR,hrmem⟩ :=
    previous_four (t-1) K e (by omega) (by omega) he
  rw [show (t-1)-1=t-2 by omega] at hr
  have hsecond := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_second) _ hfirst)) _ hrmem)
  obtain ⟨u,U,_hu,_hRU,humem⟩ :=
    previous_four (t-2) R r (by omega) (by omega) hr
  have hnil := of_decide_eq_true
    ((List.all_eq_true.mp checked_dead) _ hsecond)
  simpa only [hnil,List.not_mem_nil] using humem

/-- A supplied actual [5,14,8] row cannot have fourth coefficient3 or7. -/
theorem actual_five_fourteen_eight_fourth_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,14,8])
    (hfour : columnSum d L 3=3 ∨ columnSum d L 3=7) : False := by
  have h0 : columnSum d L 0=5 := by
    simpa using ZeroGapBWhole.prefix_value _ 3 _ hp 0 (by decide)
  have h1 : columnSum d L 1=14 := by
    simpa using ZeroGapBWhole.prefix_value _ 3 _ hp 1 (by decide)
  have h2 : columnSum d L 2=8 := by
    simpa using ZeroGapBWhole.prefix_value _ 3 _ hp 2 (by decide)
  apply actual_bad_fourth_impossible t L d ht hL hd
  rcases hfour with hc | hc <;>
    rw [prefix_four,h0,h1,h2,hc] <;> decide +kernel

#print axioms actual_five_fourteen_eight_fourth_impossible

end Actual196BSecondGrowingSeventeenInverse
