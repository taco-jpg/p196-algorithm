import P196.Actual196NongrowthFourSixteenHistory
import P196.Direct196Overflow.ForwardPrefix
import P196.Agent117P2641.Agent124FastPred

/-!
Correlated predecessor ports for the retained actual [1,3] branch.
The public doubled-second bound is reused from FourSixteenHistory. Every
older row below is the actual canonical predecessor of the same named row.
The result is a necessary restriction, not a nongrowth first-hit exclusion.
Strict compilation and dependency verification remain pending.
-/
namespace Actual196NongrowthOneThreePorts
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196NongrowthFourSixteenHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3=[q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem two_values (q : Nat → Nat) (a b : Nat)
    (hp : wordPrefix q 2=[a,b]) : q 0=a ∧ q 1=b := by
  have h := (prefix_two q).symm.trans hp
  simpa using h

private theorem three_values (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3=[a,b,c]) : q 0=a ∧ q 1=b ∧ q 2=c := by
  have h := (prefix_three q).symm.trans hp
  simpa using h

private theorem previous_three (t L A B C : Nat) (d : Nat → Nat)
    (ht : 100≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[A,B,C]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      28≤K ∧ wordPrefix (columnSum e K) 3 ∈ pred2 [A,B,C] ∧
      K+carry (columnSum e K) K=L ∧
      ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  have hL := Actual196SmallPairPredecessors.canonical_late_width t L d (by omega) hcan
  have hK := Actual196SmallPairPredecessors.canonical_late_width (t-1) K e (by omega) he
  have ha := canonical_admissible _ _ _ he
  obtain ⟨h0,h1,h2⟩ := three_values (columnSum d L) A B C hp
  have hactual := actual_longCompatible (columnSum e K) K 3 ha (by decide) (by omega)
  have himage : wordPrefix (nextColumns (columnSum e K) K) 3=[A,B,C] := by
    rw [prefix_three,hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),h0,h1,h2]
  rw [himage] at hactual
  have hmem := longCompatible_mem_pred2 hactual
  have hb := carry_bounded (columnSum e K) K ha.2.2.1 K (Nat.le_refl K)
  have hsum : K+carry (columnSum e K) K=L := by
    by_cases hz : carry (columnSum e K) K=0
    · simpa only [nextWidth,hz,if_true,Nat.add_zero] using hwidth
    · have ho : carry (columnSum e K) K=1 := by omega
      simpa only [nextWidth,ho,Nat.one_ne_zero,if_false] using hwidth
  exact ⟨e,K,he,hK,hmem,hsum,hcols⟩

private theorem large_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : 10≤q 0) : carry q K=1 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  omega

structure OneThreeTail (W : Nat) (w s z k : Nat → Nat) : Prop where
  admissible_w : Admissible W w
  admissible_s : Admissible W s
  admissible_z : Admissible W z
  admissible_k : Admissible W k
  width_w : 3≤W
  exit_w : carry w W=0
  exit_s : carry s W=0
  exit_z : carry z W=0
  exit_k : carry k W=0
  prefix_w : wordPrefix w 2=[1,3]
  prefix_s : wordPrefix s 2=[2,6]
  prefix_z : wordPrefix z 2=[4,12]
  prefix_k : wordPrefix k 2=[9,5]
  columns_ws : ∀ i, i<W → nextColumns w W i=s i
  columns_sz : ∀ i, i<W → nextColumns s W i=z i
  columns_zk : ∀ i, i<W → nextColumns z W i=k i
  next_second : nextColumns k W 1=10

private theorem doubled_second_third_exact (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3≤K)
    (hc : carry q K=0) (h0 : q 0≤9) (h1 : q 1≤9)
    (hn : nextColumns q K 1=2*q 1) :
    q 2≤9 ∧ nextColumns q K 2=2*q 2+carry q (K-3) := by
  have hsmall := small_second_double q K ha hK hc h0 h1 hn
  have hq2 : q 2≤9 := hsmall.1
  have hl1 : carry q 1=0 := by
    change (q 0+0)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hl2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [hl1]
    exact Nat.div_eq_of_lt (by omega)
  have hb2 := carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have he1 := next_column_no_overflow q K 1 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he1
  rw [hn,hl1,hl2,show K-1-1=K-2 by omega] at he1
  have hr2 : carry q (K-2)=0 := by omega
  have hl3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [hl2]
    exact Nat.div_eq_of_lt (by omega)
  have he2 := next_column_no_overflow q K 2 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he2
  rw [hl2,hl3,hr2,show K-1-2=K-3 by omega] at he2
  exact ⟨hsmall.1,by omega⟩

/-- Three following rows constrain the third coefficient of the same [1,3] row. -/
theorem one_three_correlated_third (W : Nat) (w s z k : Nat → Nat)
    (htail : OneThreeTail W w s z k) : w 2=2 ∨ w 2=3 := by
  have hW := htail.width_w
  obtain ⟨hw0,hw1⟩ := two_values w 1 3 htail.prefix_w
  obtain ⟨hs0,hs1⟩ := two_values s 2 6 htail.prefix_s
  obtain ⟨hz0,hz1⟩ := two_values z 4 12 htail.prefix_z
  obtain ⟨hk0,hk1⟩ := two_values k 9 5 htail.prefix_k
  have hwn : nextColumns w W 1=2*w 1 := by
    rw [htail.columns_ws 1 (by omega),hw1,hs1]
  have hsn : nextColumns s W 1=2*s 1 := by
    rw [htail.columns_sz 1 (by omega),hs1,hz1]
  have hkn : nextColumns k W 1=2*k 1 := by
    rw [htail.next_second,hk1]
  have hwthird := doubled_second_third_exact w W htail.admissible_w hW
    htail.exit_w (by omega) (by omega) hwn
  have hsthird := doubled_second_third_exact s W htail.admissible_s hW
    htail.exit_s (by omega) (by omega) hsn
  have hkthird := small_second_double k W htail.admissible_k hW
    htail.exit_k (by omega) (by omega) hkn
  rw [htail.columns_ws 2 (by omega)] at hwthird
  rw [htail.columns_sz 2 (by omega)] at hsthird
  have hweq := hwthird.2
  have hseq := hsthird.2
  have hkbound := hkthird.1
  have hbw := carry_bounded w W htail.admissible_w.2.2.1 (W-3) (by omega)
  have hbs := carry_bounded s W htail.admissible_s.2.2.1 (W-3) (by omega)
  have hl1 : carry z 1=0 := by
    change (z 0+0)/10=0
    rw [hz0]
  have hl2 : carry z 2=1 := by
    change (z 1+carry z 1)/10=1
    rw [hz1,hl1]
  have hb1 := carry_bounded z W htail.admissible_z.2.2.1 (W-1) (by omega)
  have hb2 := carry_bounded z W htail.admissible_z.2.2.1 (W-2) (by omega)
  have he1 := next_column_no_overflow z W 1 (by omega)
    htail.admissible_z.2.2.2.1 htail.exit_z
  simp only [Nat.reduceAdd] at he1
  rw [htail.columns_zk 1 (by omega),hk1,hz1,hl1,hl2,
    show W-1-1=W-2 by omega] at he1
  have hr2 : carry z (W-2)=1 := by omega
  have hb3 := carry_bounded z W htail.admissible_z.2.2.1 (W-3) (by omega)
  have hd := (folded_carry_transition z W 2 (by omega)
    htail.admissible_z.2.2.2.1).2
  rw [hr2,show W-1-2=W-3 by omega] at hd
  have hzlo : 9≤z 2 := by omega
  have hl3 := carry_bounded z W htail.admissible_z.2.2.1 3 (by omega)
  have he2 := next_column_no_overflow z W 2 (by omega)
    htail.admissible_z.2.2.2.1 htail.exit_z
  simp only [Nat.reduceAdd] at he2
  rw [htail.columns_zk 2 (by omega),hl2,hr2,
    show W-1-2=W-3 by omega] at he2
  have hzhi : z 2≤14 := by omega
  omega

def previousTriples : List (List Nat) :=
  [[10,2,0],[10,2,1],[10,2,10],
   [10,11,0],[10,11,1],[10,11,9],[10,11,10]]

def OlderPorts (v r : List Nat) : Prop :=
  (v=[10,2,0] ∧ r=[5,1,0]) ∨
  (v=[10,2,1] ∧ r=[5,1,0]) ∨
  (v=[10,2,10] ∧ r=[5,1,5]) ∨
  (v=[10,2,10] ∧ r=[9,12,7]) ∨
  (v=[10,11,0] ∧ r=[5,5,10]) ∨
  (v=[10,11,1] ∧ r=[5,5,10]) ∨
  (v=[10,11,9] ∧ r=[5,5,9]) ∨
  (v=[10,11,9] ∧ r=[5,5,14]) ∨
  (v=[10,11,10] ∧ r=[5,5,15])

local instance olderPortsDecidable (v r : List Nat) :
    Decidable (OlderPorts v r) := by
  unfold OlderPorts
  infer_instance

private theorem checked_one_three_two :
    (pred2 [1,3,2]).all (fun w => decide (w∈previousTriples))=true := by
  decide +kernel

private theorem checked_one_three_three :
    (pred2 [1,3,3]).all (fun w => decide (w∈previousTriples))=true := by
  decide +kernel

private theorem checked_older :
    previousTriples.all (fun v =>
      (pred2 v).all (fun r => decide (OlderPorts v r ∨ r=[9,12,16])))=true := by
  decide +kernel

private theorem missing_nine_twelve_sixteen :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [9,12,16])=none := by
  decide +kernel

/-- Two earlier witnesses retain all nine correlated prefix alternatives. -/
theorem actual_one_three_previous_ports
    (t W : Nat) (d s z k : Nat → Nat)
    (ht : 102≤t) (hcan : Canonical (orbit 196 t) d W)
    (htail : OneThreeTail W (columnSum d W) s z k) :
    ∃ (v r : Nat → Nat) (V R : Nat),
      Canonical (orbit 196 (t-1)) v V ∧
      Canonical (orbit 196 (t-2)) r R ∧
      28≤V ∧ 28≤R ∧
      carry (columnSum v V) V=1 ∧ V+1=W ∧
      R+carry (columnSum r R) R=V ∧
      OlderPorts (wordPrefix (columnSum v V) 3) (wordPrefix (columnSum r R) 3) ∧
      (∀ i, i<W → nextColumns (columnSum v V) V i=columnSum d W i) ∧
      ∀ i, i<V → nextColumns (columnSum r R) R i=columnSum v V i := by
  have hthird := one_three_correlated_third W (columnSum d W) s z k htail
  obtain ⟨hd0,hd1⟩ := two_values (columnSum d W) 1 3 htail.prefix_w
  have hp : wordPrefix (columnSum d W) 3=[1,3,columnSum d W 2] := by
    rw [prefix_three,hd0,hd1]
  obtain ⟨v,V,hv,hV,hmemv,hwidthv,hvd⟩ :=
    previous_three t W 1 3 (columnSum d W 2) d (by omega) hcan hp
  have hchecked :
      (pred2 [1,3,columnSum d W 2]).all
        (fun w => decide (w∈previousTriples))=true := by
    rcases hthird with h2 | h3
    · rw [h2]
      exact checked_one_three_two
    · rw [h3]
      exact checked_one_three_three
  have hvmem := of_decide_eq_true ((List.all_eq_true.mp hchecked) _ hmemv)
  have hv0 : columnSum v V 0=10 := by
    simp only [previousTriples,List.mem_cons,List.mem_singleton] at hvmem
    rcases hvmem with hv0 | hv1 | hv10 | hv11 | hv12 | hv19 | hv110
    · exact (three_values _ 10 2 0 hv0).1
    · exact (three_values _ 10 2 1 hv1).1
    · exact (three_values _ 10 2 10 hv10).1
    · exact (three_values _ 10 11 0 hv11).1
    · exact (three_values _ 10 11 1 hv12).1
    · exact (three_values _ 10 11 9 hv19).1
    · exact (three_values _ 10 11 10 hv110).1
  have hav := canonical_admissible _ _ _ hv
  have hcv := large_head_carry (columnSum v V) V hav (by omega)
  have hVW : V+1=W := by simpa only [hcv] using hwidthv
  obtain ⟨r,R,hr,hR,hmemr0,hwidthr,hrv⟩ :=
    previous_three (t-1) V (columnSum v V 0) (columnSum v V 1)
      (columnSum v V 2) v (by omega) hv (prefix_three (columnSum v V))
  rw [show (t-1)-1=t-2 by omega] at hr
  have hmemr : wordPrefix (columnSum r R) 3∈pred2 (wordPrefix (columnSum v V) 3) := by
    rw [prefix_three (columnSum v V)]
    exact hmemr0
  have hall := (List.all_eq_true.mp checked_older) _ hvmem
  have hports := of_decide_eq_true ((List.all_eq_true.mp hall) _ hmemr)
  have hgood : OlderPorts (wordPrefix (columnSum v V) 3)
      (wordPrefix (columnSum r R) 3) := by
    rcases hports with hgood | hbad
    · exact hgood
    · obtain ⟨_hw,hm⟩ := ForwardPrefix.late_prefix_mem (t-2) R r hr (by omega)
      unfold Agent124.Forward.Mem at hm
      rw [hbad,missing_nine_twelve_sixteen] at hm
      exact False.elim (Bool.false_ne_true hm)
  exact ⟨v,r,V,R,hv,hr,hV,hR,hcv,hVW,hwidthr,hgood,hvd,hrv⟩

#print axioms one_three_correlated_third
#print axioms actual_one_three_previous_ports
end Actual196NongrowthOneThreePorts
