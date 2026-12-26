import P196.Actual196NongrowthOneThreePorts

/-!
The retained [5,1,0] predecessor cannot occur in the same [1,3] tail.
Three genuine older rows force its fourth coefficient to be zero. Five
ordinary forward links then force [9,4], contradicting the retained [9,5].
All canonical witnesses and complete column links remain explicit.
This excludes two coupled ports, not the entire nongrowth first-hit case.
Strict compilation and dependency verification remain pending.
-/
namespace Actual196NongrowthFiveOneZeroHistory
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196NongrowthOneThreePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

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

private theorem prefix_four_take_two (q : Nat → Nat) :
    (wordPrefix q 4).take 2=wordPrefix q 2 := by
  rw [prefix_four,prefix_two]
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

def badFourthWords : List (List Nat) :=
  (List.range 18).map (fun j => [5,1,0,j+1])

def firstOlderWords : List (List Nat) :=
  (List.range 9).map (fun j => [2,10,9,j+10])

def secondOlderWords : List (List Nat) :=
  [[1,5,4,15],[1,5,4,16],[1,5,4,17],[1,5,4,18],[11,8,10,18]]

def excludedTriples : List (List Nat) :=
  [[11,8,1],[11,17,1],[11,17,10]]

private theorem checked_first :
    badFourthWords.all (fun w =>
      (pred2 w).all (fun v => decide (v∈firstOlderWords)))=true := by
  decide +kernel

private theorem checked_second :
    firstOlderWords.all (fun w =>
      (pred2 w).all (fun v =>
        decide (v∈secondOlderWords ∨ v.take 3∈excludedTriples)))=true := by
  decide +kernel

private theorem checked_dead :
    secondOlderWords.all (fun w => decide (pred2 w=[]))=true := by
  decide +kernel

private theorem checked_missing :
    excludedTriples.all (fun w =>
      decide (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode w)=none))=true := by
  decide +kernel

/-- A fourth-column restriction obtained from three genuine older rows. -/
theorem actual_five_one_zero_fourth
    (t L : Nat) (d : Nat → Nat)
    (ht : 103≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,1,0]) :
    columnSum d L 3=0 := by
  have hL := Actual196SmallPairPredecessors.canonical_late_width t L d (by omega) hcan
  have ha := canonical_admissible _ _ _ hcan
  have hbound := ha.2.2.1 3 (by omega)
  obtain ⟨h0,h1,h2⟩ := three_values (columnSum d L) 5 1 0 hp
  by_cases hyes : columnSum d L 3=0
  · exact hyes
  · apply False.elim
    have hbad : wordPrefix (columnSum d L) 4∈badFourthWords := by
      rw [prefix_four,h0,h1,h2]
      unfold badFourthWords
      apply List.mem_map.mpr
      refine ⟨columnSum d L 3-1,List.mem_range.mpr (by omega),?_⟩
      have he : columnSum d L 3-1+1=columnSum d L 3 := by omega
      rw [he]
    obtain ⟨e,K,he,_hK,hemem⟩ := previous_four t L d (by omega) hcan
    have hfirst := of_decide_eq_true
      ((List.all_eq_true.mp ((List.all_eq_true.mp checked_first) _ hbad)) _ hemem)
    obtain ⟨r,R,hr,_hR,hrmem⟩ := previous_four (t-1) K e (by omega) he
    rw [show (t-1)-1=t-2 by omega] at hr
    have hsecond := of_decide_eq_true
      ((List.all_eq_true.mp ((List.all_eq_true.mp checked_second) _ hfirst)) _ hrmem)
    have hgood : wordPrefix (columnSum r R) 4∈secondOlderWords := by
      rcases hsecond with hgood | hbad3
      · exact hgood
      · have hnone := of_decide_eq_true
          ((List.all_eq_true.mp checked_missing) _ hbad3)
        rw [prefix_four_take_three] at hnone
        obtain ⟨_hwidth,hm⟩ := ForwardPrefix.late_prefix_mem (t-2) R r hr (by omega)
        unfold Agent124.Forward.Mem at hm
        rw [hnone] at hm
        exact False.elim (Bool.false_ne_true hm)
    obtain ⟨u,U,_hu,_hU,humem⟩ := previous_four (t-2) R r (by omega) hr
    have hnil := of_decide_eq_true ((List.all_eq_true.mp checked_dead) _ hgood)
    simpa only [hnil,List.not_mem_nil] using humem

def forwardWords (ws : List (List Nat)) : List (List Nat) :=
  ws.flatMap (fun w => [forwardPrefix w 0,forwardPrefix w 1])

def forwardLevel : Nat → List (List Nat)
  | 0 => [[5,1,0,0]]
  | n+1 => forwardWords (forwardLevel n)

private theorem checked_forward_five :
    (forwardLevel 5).all (fun w => decide (w.take 2=[9,4]))=true := by
  decide +kernel

private theorem next_four_mem
    (q r : Nat → Nat) (K M : Nat) (ws : List (List Nat))
    (ha : Admissible K q) (hK : 4≤K) (hM : 4≤M)
    (hcols : ∀ i, i<M → nextColumns q K i=r i)
    (hmem : wordPrefix q 4∈ws) :
    wordPrefix r 4∈forwardWords ws := by
  have heq : forwardPrefix (wordPrefix q 4) (carry q (K-4))=
      wordPrefix r 4 := by
    rw [actual_forwardPrefix q K 4 ha hK,prefix_four,prefix_four,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]
  have hb := carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hbit : carry q (K-4)=0 ∨ carry q (K-4)=1 := by omega
  unfold forwardWords
  apply List.mem_flatMap.mpr
  refine ⟨wordPrefix q 4,hmem,?_⟩
  rw [←heq]
  rcases hbit with hzero | hone
  · rw [hzero]
    simp only [List.mem_cons,List.mem_singleton]
    exact Or.inl rfl
  · rw [hone]
    simp only [List.mem_cons,List.mem_singleton]
    exact Or.inr rfl

/-- The same five forward links force [9,4] rather than the retained [9,5]. -/
theorem five_one_zero_tail_impossible
    (R V W : Nat) (r v w s z k : Nat → Nat)
    (har : Admissible R r) (hav : Admissible V v)
    (hR : 4≤R) (hV : 4≤V) (hW : 4≤W)
    (htail : OneThreeTail W w s z k)
    (hp : wordPrefix r 4=[5,1,0,0])
    (hrv : ∀ i, i<V → nextColumns r R i=v i)
    (hvw : ∀ i, i<W → nextColumns v V i=w i) : False := by
  have h0 : wordPrefix r 4∈forwardLevel 0 := by
    simpa only [forwardLevel,List.mem_singleton] using hp
  have h1 : wordPrefix v 4∈forwardLevel 1 :=
    next_four_mem r v R V (forwardLevel 0) har hR hV hrv h0
  have h2 : wordPrefix w 4∈forwardLevel 2 :=
    next_four_mem v w V W (forwardLevel 1) hav hV hW hvw h1
  have h3 : wordPrefix s 4∈forwardLevel 3 :=
    next_four_mem w s W W (forwardLevel 2) htail.admissible_w
      hW hW htail.columns_ws h2
  have h4 : wordPrefix z 4∈forwardLevel 4 :=
    next_four_mem s z W W (forwardLevel 3) htail.admissible_s
      hW hW htail.columns_sz h3
  have h5 : wordPrefix k 4∈forwardLevel 5 :=
    next_four_mem z k W W (forwardLevel 4) htail.admissible_z
      hW hW htail.columns_zk h4
  have hk := of_decide_eq_true ((List.all_eq_true.mp checked_forward_five) _ h5)
  rw [prefix_four_take_two,htail.prefix_k] at hk
  cases hk

def ReducedOlderPorts (v r : List Nat) : Prop :=
  (v=[10,2,10] ∧ r=[5,1,5]) ∨
  (v=[10,2,10] ∧ r=[9,12,7]) ∨
  (v=[10,11,0] ∧ r=[5,5,10]) ∨
  (v=[10,11,1] ∧ r=[5,5,10]) ∨
  (v=[10,11,9] ∧ r=[5,5,9]) ∨
  (v=[10,11,9] ∧ r=[5,5,14]) ∨
  (v=[10,11,10] ∧ r=[5,5,15])

/-- Two impossible ports are removed without replacing either older witness. -/
theorem actual_one_three_reduced_ports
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
      (∀ i, i<W → nextColumns (columnSum v V) V i=columnSum d W i) ∧
      ∀ i, i<V → nextColumns (columnSum r R) R i=columnSum v V i := by
  obtain ⟨v,r,V,R,hv,hr,hV,hR,hcv,hVW,hRV,hports,hvd,hrv⟩ :=
    actual_one_three_previous_ports t W d s z k (by omega) hcan htail
  have hnot : wordPrefix (columnSum r R) 3≠[5,1,0] := by
    intro hbad
    have hzero := actual_five_one_zero_fourth (t-2) R r (by omega) hr hbad
    obtain ⟨h0,h1,h2⟩ := three_values (columnSum r R) 5 1 0 hbad
    have hp4 : wordPrefix (columnSum r R) 4=[5,1,0,0] := by
      rw [prefix_four,h0,h1,h2,hzero]
    exact five_one_zero_tail_impossible R V W (columnSum r R) (columnSum v V)
      (columnSum d W) s z k (canonical_admissible _ _ _ hr)
      (canonical_admissible _ _ _ hv) (by omega) (by omega) (by omega)
      htail hp4 hrv hvd
  have hgood : ReducedOlderPorts (wordPrefix (columnSum v V) 3)
      (wordPrefix (columnSum r R) 3) := by
    rcases hports with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact False.elim (hnot h0.2)
    · exact False.elim (hnot h1.2)
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h4))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8)))))
  exact ⟨v,r,V,R,hv,hr,hV,hR,hcv,hVW,hRV,hgood,hvd,hrv⟩

#print axioms actual_five_one_zero_fourth
#print axioms five_one_zero_tail_impossible
#print axioms actual_one_three_reduced_ports
end Actual196NongrowthFiveOneZeroHistory
