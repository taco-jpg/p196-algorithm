import P196.Actual196NongrowthFiveOneZeroHistory

/-!
Fourth-column restrictions on the same retained older [1,3] port rows.
The proof uses three genuine earlier rows and one existing W3 exclusion.
It preserves all seven coupled ports; it is not a complete nongrowth exclusion.
Strict compilation and dependency verification remain pending.
-/
namespace Actual196NongrowthOneThreeFourthPorts
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196NongrowthOneThreePorts Actual196NongrowthFiveOneZeroHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3=[q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4=[q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_four_take_three (q : Nat → Nat) :
    (wordPrefix q 4).take 3=wordPrefix q 3 := by
  rw [prefix_four,prefix_three]
  rfl

private theorem three_values (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3=[a,b,c]) : q 0=a ∧ q 1=b ∧ q 2=c := by
  have h := (prefix_three q).symm.trans hp
  simpa using h

private theorem previous_four (t L : Nat) (d : Nat → Nat)
    (ht : 100≤t) (hcan : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      28≤K ∧ wordPrefix (columnSum e K) 4 ∈
        pred2 (wordPrefix (columnSum d L) 4) := by
  obtain ⟨e,K,he,_hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  have hL := Actual196SmallPairPredecessors.canonical_late_width t L d (by omega) hcan
  have hK := Actual196SmallPairPredecessors.canonical_late_width (t-1) K e (by omega) he
  have ha := canonical_admissible _ _ _ he
  have hactual := actual_longCompatible (columnSum e K) K 4 ha (by decide) (by omega)
  have himage : wordPrefix (nextColumns (columnSum e K) K) 4=
      wordPrefix (columnSum d L) 4 := by
    rw [prefix_four,prefix_four,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]
  rw [himage] at hactual
  exact ⟨e,K,he,hK,longCompatible_mem_pred2 hactual⟩

def badWords : List (List Nat) :=
  [[5,1,5,0],[5,1,5,1],[5,1,5,2],[5,1,5,3],[5,1,5,4],[9,12,7,0],[9,12,7,1],[9,12,7,2],[9,12,7,15],[9,12,7,16],[9,12,7,17],[9,12,7,18],[5,5,9,0],[5,5,9,1],[5,5,9,2],[5,5,9,3],[5,5,9,4],[5,5,15,0],[5,5,15,17],[5,5,15,18]]

def firstWords : List (List Nat) :=
  [[2,10,12,0],[2,10,12,1],[2,12,14,0],[2,12,14,1],[2,12,17,8]]

def secondWords : List (List Nat) :=
  [[1,5,6,0],[1,6,7,0],[1,6,8,14]]

private theorem checked_first :
    badWords.all (fun w => (pred2 w).all (fun v =>
      decide (v∈firstWords ∨ v.take 3=[4,16,3])))=true := by
  decide +kernel

private theorem checked_second :
    firstWords.all (fun w => (pred2 w).all
      (fun v => decide (v∈secondWords)))=true := by
  decide +kernel

private theorem checked_dead :
    secondWords.all (fun w => decide (pred2 w=[]))=true := by
  decide +kernel

private theorem missing_four_sixteen_three :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [4,16,3])=none := by
  decide +kernel

private theorem actual_bad_fourth_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 102≤t) (hcan : Canonical (orbit 196 t) d L)
    (hbad : wordPrefix (columnSum d L) 4∈badWords) : False := by
  obtain ⟨e,K,he,_hK,hemem⟩ := previous_four t L d (by omega) hcan
  have hfirst := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_first) _ hbad)) _ hemem)
  have hgood : wordPrefix (columnSum e K) 4∈firstWords := by
    rcases hfirst with hgood | hbad3
    · exact hgood
    · rw [prefix_four_take_three] at hbad3
      obtain ⟨_hwidth,hm⟩ := ForwardPrefix.late_prefix_mem (t-1) K e he (by omega)
      unfold Agent124.Forward.Mem at hm
      rw [hbad3,missing_four_sixteen_three] at hm
      exact False.elim (Bool.false_ne_true hm)
  obtain ⟨r,R,hr,_hR,hrmem⟩ := previous_four (t-1) K e (by omega) he
  rw [show (t-1)-1=t-2 by omega] at hr
  have hsecond := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_second) _ hgood)) _ hrmem)
  obtain ⟨u,U,_hu,_hU,humem⟩ := previous_four (t-2) R r (by omega) hr
  have hnil := of_decide_eq_true ((List.all_eq_true.mp checked_dead) _ hsecond)
  simpa only [hnil,List.not_mem_nil] using humem

def FourthBounds (q : Nat → Nat) : Prop :=
  (wordPrefix q 3=[5,1,5] → 5≤q 3) ∧
  (wordPrefix q 3=[9,12,7] → 3≤q 3 ∧ q 3≤14) ∧
  (wordPrefix q 3=[5,5,9] → 5≤q 3) ∧
  (wordPrefix q 3=[5,5,15] → 1≤q 3 ∧ q 3≤16)

/-- All four restrictions concern the same supplied actual canonical row. -/
theorem actual_fourth_bounds
    (t L : Nat) (d : Nat → Nat)
    (ht : 102≤t) (hcan : Canonical (orbit 196 t) d L) :
    FourthBounds (columnSum d L) := by
  have hL := Actual196SmallPairPredecessors.canonical_late_width t L d (by omega) hcan
  have ha := canonical_admissible _ _ _ hcan
  have hbound := ha.2.2.1 3 (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro hp
    obtain ⟨h0,h1,h2⟩ := three_values (columnSum d L) 5 1 5 hp
    by_cases hyes : 5≤columnSum d L 3
    · exact hyes
    · apply False.elim
      apply actual_bad_fourth_impossible t L d ht hcan
      have hcases : columnSum d L 3=0 ∨ columnSum d L 3=1 ∨ columnSum d L 3=2 ∨ columnSum d L 3=3 ∨ columnSum d L 3=4 := by omega
      rcases hcases with hc | hc | hc | hc | hc <;>
        rw [prefix_four,h0,h1,h2,hc] <;> decide +kernel
  · intro hp
    obtain ⟨h0,h1,h2⟩ := three_values (columnSum d L) 9 12 7 hp
    by_cases hyes : 3≤columnSum d L 3 ∧ columnSum d L 3≤14
    · exact hyes
    · apply False.elim
      apply actual_bad_fourth_impossible t L d ht hcan
      have hcases : columnSum d L 3=0 ∨ columnSum d L 3=1 ∨ columnSum d L 3=2 ∨ columnSum d L 3=15 ∨ columnSum d L 3=16 ∨ columnSum d L 3=17 ∨ columnSum d L 3=18 := by omega
      rcases hcases with hc | hc | hc | hc | hc | hc | hc <;>
        rw [prefix_four,h0,h1,h2,hc] <;> decide +kernel
  · intro hp
    obtain ⟨h0,h1,h2⟩ := three_values (columnSum d L) 5 5 9 hp
    by_cases hyes : 5≤columnSum d L 3
    · exact hyes
    · apply False.elim
      apply actual_bad_fourth_impossible t L d ht hcan
      have hcases : columnSum d L 3=0 ∨ columnSum d L 3=1 ∨ columnSum d L 3=2 ∨ columnSum d L 3=3 ∨ columnSum d L 3=4 := by omega
      rcases hcases with hc | hc | hc | hc | hc <;>
        rw [prefix_four,h0,h1,h2,hc] <;> decide +kernel
  · intro hp
    obtain ⟨h0,h1,h2⟩ := three_values (columnSum d L) 5 5 15 hp
    by_cases hyes : 1≤columnSum d L 3 ∧ columnSum d L 3≤16
    · exact hyes
    · apply False.elim
      apply actual_bad_fourth_impossible t L d ht hcan
      have hcases : columnSum d L 3=0 ∨ columnSum d L 3=17 ∨ columnSum d L 3=18 := by omega
      rcases hcases with hc | hc | hc <;>
        rw [prefix_four,h0,h1,h2,hc] <;> decide +kernel

/-- Preserve the exact v,r witnesses and both complete incoming row links. -/
theorem actual_one_three_fourth_ports
    (t W : Nat) (d s z k : Nat → Nat)
    (ht : 105≤t) (hcan : Canonical (orbit 196 t) d W)
    (htail : OneThreeTail W (columnSum d W) s z k) :
    ∃ (v r : Nat → Nat) (V R : Nat),
      Canonical (orbit 196 (t-1)) v V ∧
      Canonical (orbit 196 (t-2)) r R ∧
      28≤V ∧ 28≤R ∧
      carry (columnSum v V) V=1 ∧ V+1=W ∧
      R+carry (columnSum r R) R=V ∧
      ReducedOlderPorts (wordPrefix (columnSum v V) 3) (wordPrefix (columnSum r R) 3) ∧
      FourthBounds (columnSum r R) ∧
      (∀ i, i<W → nextColumns (columnSum v V) V i=columnSum d W i) ∧
      ∀ i, i<V → nextColumns (columnSum r R) R i=columnSum v V i := by
  obtain ⟨v,r,V,R,hv,hr,hV,hR,hcv,hVW,hRV,hports,hvd,hrv⟩ :=
    actual_one_three_reduced_ports t W d s z k ht hcan htail
  have hfour := actual_fourth_bounds (t-2) R r (by omega) hr
  exact ⟨v,r,V,R,hv,hr,hV,hR,hcv,hVW,hRV,hports,hfour,hvd,hrv⟩

#print axioms actual_fourth_bounds
#print axioms actual_one_three_fourth_ports

end Actual196NongrowthOneThreeFourthPorts
