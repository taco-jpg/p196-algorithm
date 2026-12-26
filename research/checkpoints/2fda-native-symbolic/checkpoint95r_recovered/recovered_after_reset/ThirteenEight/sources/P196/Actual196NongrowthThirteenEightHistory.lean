import P196.Actual196SmallPairPredecessors
import P196.Direct196Overflow.ForwardPrefix
import P196.Agent117P2641.Agent124FastPred

/-!
Reconstructed source for the preserved [13,8] actual predecessor result.
The earlier computed-only text was lost in a runtime reset. This replacement
has its own identity. The same q -> u -> k rows and every ordinary column
link are retained. W3 is used only on canonical orbit196 predecessors at
absolute times at least100. Strict verification remains pending.
-/
namespace Actual196NongrowthThirteenEightHistory
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3=[q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem small_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0≤8) : carry q K=0 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hz : (q 0+carry q (K-1))/10=0 := Nat.div_eq_of_lt (by omega)
  exact he.trans hz

private theorem large_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : 10≤q 0) : carry q K=1 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  omega

private theorem small_second_double
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3≤K) (hc : carry q K=0)
    (h0 : q 0≤9) (h1 : q 1≤8)
    (hn : nextColumns q K 1=2*q 1) :
    q 2≤9 ∧ 2*q 2≤nextColumns q K 2 := by
  have hl1 : carry q 1=0 := by
    change (q 0+0)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hl2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [hl1]
    exact Nat.div_eq_of_lt (by omega)
  have hb := carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hd1 := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  rw [show K-1-1=K-2 by omega] at hd1
  have hz : (q 1+carry q (K-2))/10=0 := Nat.div_eq_of_lt (by omega)
  have hr1 : carry q (K-1)=0 := hd1.trans hz
  have he1 := next_column_no_overflow q K 1 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he1
  rw [hn,hl1,hl2,hr1,show K-1-1=K-2 by omega] at he1
  have hr2 : carry q (K-2)=0 := by omega
  have hd2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hr2,show K-1-2=K-3 by omega] at hd2
  have hq2 : q 2≤9 := by omega
  have hl3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [hl2]
    exact Nat.div_eq_of_lt (by omega)
  have he2 := next_column_no_overflow q K 2 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he2
  rw [hl2,hl3,hr2,show K-1-2=K-3 by omega] at he2
  exact ⟨hq2,by omega⟩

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

private theorem missing_thirteen_eight_outside :
    ∀ c : Fin 19, (c.val≠9 ∧ c.val<13) →
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [13,8,c.val])=none := by
  decide +kernel

private theorem guarded_thirteen_eight (q : Nat → Nat)
    (h0 : q 0=13) (h1 : q 1=8) (h2 : q 2≤18)
    (hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    q 2=9 ∨ 13≤q 2 := by
  by_contra h
  have hout : q 2≠9 ∧ q 2<13 := by omega
  have hx := missing_thirteen_eight_outside ⟨q 2,by omega⟩ hout
  unfold Agent124.Forward.Mem at hm
  rw [prefix_three,h0,h1,hx] at hm
  exact Bool.false_ne_true hm

private theorem four_twelve_third_bounds (u k : Nat → Nat) (K : Nat)
    (hu : Admissible K u) (hk : Admissible K k) (hK : 3≤K)
    (huc : carry u K=0) (hkc : carry k K=0)
    (hu0 : u 0=4) (hu1 : u 1=12) (hk0 : k 0=9) (hk1 : k 1=5)
    (huk : ∀ i, i<K → nextColumns u K i=k i)
    (hn : nextColumns k K 1=10) : 9≤u 2 ∧ u 2≤14 := by
  have hkn : nextColumns k K 1=2*k 1 := by rw [hn,hk1]
  have hsmall := small_second_double k K hk hK hkc (by omega) (by omega) hkn
  have hl1 : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hu0]
  have hl2 : carry u 2=1 := by
    change (u 1+carry u 1)/10=1
    rw [hu1,hl1]
  have hb1 := carry_bounded u K hu.2.2.1 (K-1) (by omega)
  have hb2 := carry_bounded u K hu.2.2.1 (K-2) (by omega)
  have he1 := next_column_no_overflow u K 1 (by omega) hu.2.2.2.1 huc
  simp only [Nat.reduceAdd] at he1
  rw [huk 1 (by omega),hk1,hu1,hl1,hl2,show K-1-1=K-2 by omega] at he1
  have hr2 : carry u (K-2)=1 := by omega
  have hb3 := carry_bounded u K hu.2.2.1 (K-3) (by omega)
  have hd := (folded_carry_transition u K 2 (by omega) hu.2.2.2.1).2
  rw [hr2,show K-1-2=K-3 by omega] at hd
  have hlo : 9≤u 2 := by omega
  have hl3 := carry_bounded u K hu.2.2.1 3 (by omega)
  have he2 := next_column_no_overflow u K 2 (by omega) hu.2.2.2.1 huc
  simp only [Nat.reduceAdd] at he2
  rw [huk 2 (by omega),hl2,hr2,show K-1-2=K-3 by omega] at he2
  exact ⟨hlo,by omega⟩

/-- The W3 row is the same growth source of the two following physical rows. -/
theorem thirteen_eight_correlated_third
    (q u k : Nat → Nat) (R K : Nat)
    (hq : Admissible R q) (hu : Admissible K u) (hk : Admissible K k)
    (hR : 3≤R) (hK : 3≤K)
    (hqc : carry q R=1) (huc : carry u K=0) (hkc : carry k K=0)
    (hq0 : q 0=13) (hq1 : q 1=8)
    (hu0 : u 0=4) (hu1 : u 1=12) (hk0 : k 0=9) (hk1 : k 1=5)
    (hqu : ∀ i, i<K → nextColumns q R i=u i)
    (huk : ∀ i, i<K → nextColumns u K i=k i)
    (hn : nextColumns k K 1=10)
    (hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    q 2=13 ∨ q 2=14 ∨ q 2=15 := by
  have hub := four_twelve_third_bounds u k K hu hk hK huc hkc hu0 hu1 hk0 hk1 huk hn
  have hbound := hq.2.2.1 2 (by omega)
  have hchoices := guarded_thirteen_eight q hq0 hq1 hbound hm
  have hl1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [hq0]
  have hl2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [hq1,hl1]
  have he1 := next_column_overflow_interior q R 1 (by decide) (by omega) hq.2.2.2.1 hqc
  simp only [Nat.reduceAdd,Nat.sub_self,Nat.sub_zero] at he1
  rw [show R-1+1=R by omega,hqu 1 (by omega),hu1,hq0,hq1,hl1,hl2,hqc] at he1
  have hr1 : carry q (R-1)=0 := by omega
  have hb2 := carry_bounded q R hq.2.2.1 (R-2) (by omega)
  have he2 := next_column_overflow_interior q R 2 (by decide) (by omega) hq.2.2.2.1 hqc
  simp only [Nat.reduceAdd] at he2
  rw [show R-2+1=R-1 by omega,hqu 2 (by omega),hq1,hl2,hr1] at he2
  rcases hchoices with hnine | hlarge
  · have hl3 : carry q 3=0 := by
      change (q 2+carry q 2)/10=0
      rw [hnine,hl2]
    rw [hnine,hl3] at he2
    omega
  · have hl3 : carry q 3=1 := by
      change (q 2+carry q 2)/10=1
      rw [hl2]
      omega
    have hb3 := carry_bounded q R hq.2.2.1 (R-3) (by omega)
    have hd := (folded_carry_transition q R 2 (by omega) hq.2.2.2.1).2
    rw [show R-1-2=R-3 by omega] at hd
    have hr2 : carry q (R-2)=1 := by omega
    rw [hl3,hr2] at he2
    omega

private theorem checked_thirteen_thirteen :
    (pred2 [13,8,13]).all (fun w => decide (w=[6,14,6] ∨ w=[6,14,7]))=true := by
  decide +kernel
private theorem checked_thirteen_fourteen :
    (pred2 [13,8,14]).all (fun w => decide (w=[6,14,6] ∨ w=[6,14,7]))=true := by
  decide +kernel
private theorem checked_thirteen_fifteen :
    (pred2 [13,8,15]).all (fun w => decide (w=[6,14,6] ∨ w=[6,14,7]))=true := by
  decide +kernel
private theorem checked_six_six :
    (pred2 [6,14,6]).all (fun w => decide (w=[3,7,3] ∨ w=[15,17,9]))=true := by
  decide +kernel
private theorem checked_six_seven :
    (pred2 [6,14,7]).all (fun w => decide (w=[3,7,3] ∨ w=[15,17,9]))=true := by
  decide +kernel
private theorem checked_three :
    (pred2 [3,7,3]).all (fun w => decide (w=[1,13,11] ∨ w=[12,13,9]))=true := by
  decide +kernel
private theorem missing_fifteen_seventeen_nine :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [15,17,9])=none := by
  decide +kernel
private theorem missing_one_thirteen_eleven :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [1,13,11])=none := by
  decide +kernel

/-- Three genuine older canonical rows retain every next-column equality. -/
theorem actual_thirteen_eight_older_history
    (t R K : Nat) (d : Nat → Nat) (u k : Nat → Nat)
    (ht : 103≤t) (hcan : Canonical (orbit 196 t) d R)
    (hu : Admissible K u) (hk : Admissible K k) (hRK : R+1=K)
    (hqc : carry (columnSum d R) R=1)
    (huc : carry u K=0) (hkc : carry k K=0)
    (hp : wordPrefix (columnSum d R) 2=[13,8])
    (hu0 : u 0=4) (hu1 : u 1=12) (hk0 : k 0=9) (hk1 : k 1=5)
    (hqu : ∀ i, i<K → nextColumns (columnSum d R) R i=u i)
    (huk : ∀ i, i<K → nextColumns u K i=k i)
    (hn : nextColumns k K 1=10) :
    ∃ e6 e3 e12 : Nat → Nat,
      Canonical (orbit 196 (t-1)) e6 R ∧
      Canonical (orbit 196 (t-2)) e3 R ∧
      Canonical (orbit 196 (t-3)) e12 (R-1) ∧ 28≤R-1 ∧
      carry (columnSum e6 R) R=0 ∧ carry (columnSum e3 R) R=0 ∧
      carry (columnSum e12 (R-1)) (R-1)=1 ∧
      (wordPrefix (columnSum e6 R) 3=[6,14,6] ∨
       wordPrefix (columnSum e6 R) 3=[6,14,7]) ∧
      wordPrefix (columnSum e3 R) 3=[3,7,3] ∧
      wordPrefix (columnSum e12 (R-1)) 3=[12,13,9] ∧
      (∀ i, i<R → nextColumns (columnSum e6 R) R i=columnSum d R i) ∧
      (∀ i, i<R → nextColumns (columnSum e3 R) R i=columnSum e6 R i) ∧
      ∀ i, i<R → nextColumns (columnSum e12 (R-1)) (R-1) i=columnSum e3 R i := by
  have hR := Actual196SmallPairPredecessors.canonical_late_width t R d (by omega) hcan
  have hqa := canonical_admissible _ _ _ hcan
  obtain ⟨hq0,hq1⟩ := two_values (columnSum d R) 13 8 hp
  obtain ⟨_hw,hm⟩ := ForwardPrefix.late_prefix_mem t R d hcan (by omega)
  have hthird := thirteen_eight_correlated_third (columnSum d R) u k R K
    hqa hu hk (by omega) (by omega) hqc huc hkc hq0 hq1 hu0 hu1 hk0 hk1 hqu huk hn hm
  have hp3 : wordPrefix (columnSum d R) 3=[13,8,columnSum d R 2] := by
    rw [prefix_three,hq0,hq1]
  obtain ⟨e6,R6,h6,hR6,hmem6,hwidth6,h6q⟩ :=
    previous_three t R 13 8 (columnSum d R 2) d (by omega) hcan hp3
  have hcheck6 :
      (pred2 [13,8,columnSum d R 2]).all
        (fun w => decide (w=[6,14,6] ∨ w=[6,14,7]))=true := by
    rcases hthird with h13 | h14 | h15
    · rw [h13]
      exact checked_thirteen_thirteen
    · rw [h14]
      exact checked_thirteen_fourteen
    · rw [h15]
      exact checked_thirteen_fifteen
  have hp6 := of_decide_eq_true ((List.all_eq_true.mp hcheck6) _ hmem6)
  have h60 : columnSum e6 R6 0=6 := by
    rcases hp6 with hs | hs
    · exact (three_values _ 6 14 6 hs).1
    · exact (three_values _ 6 14 7 hs).1
  have ha6 := canonical_admissible _ _ _ h6
  have hc6 := small_head_carry (columnSum e6 R6) R6 ha6 (by omega)
  have heq6 : R6=R := by simpa only [hc6,Nat.add_zero] using hwidth6
  subst R6
  have h61 : columnSum e6 R 1=14 := by
    rcases hp6 with hs | hs
    · exact (three_values _ 6 14 6 hs).2.1
    · exact (three_values _ 6 14 7 hs).2.1
  have h62 : columnSum e6 R 2=6 ∨ columnSum e6 R 2=7 := by
    rcases hp6 with hs | hs
    · exact Or.inl (three_values _ 6 14 6 hs).2.2
    · exact Or.inr (three_values _ 6 14 7 hs).2.2
  have hp6full : wordPrefix (columnSum e6 R) 3=[6,14,columnSum e6 R 2] := by
    rw [prefix_three,h60,h61]
  obtain ⟨e3,R3,h3,hR3,hmem3,hwidth3,h36⟩ :=
    previous_three (t-1) R 6 14 (columnSum e6 R 2) e6 (by omega) h6 hp6full
  rw [show (t-1)-1=t-2 by omega] at h3
  have hcheck3 :
      (pred2 [6,14,columnSum e6 R 2]).all
        (fun w => decide (w=[3,7,3] ∨ w=[15,17,9]))=true := by
    rcases h62 with h66 | h67
    · rw [h66]
      exact checked_six_six
    · rw [h67]
      exact checked_six_seven
  have hchoices3 := of_decide_eq_true ((List.all_eq_true.mp hcheck3) _ hmem3)
  have hp3old : wordPrefix (columnSum e3 R3) 3=[3,7,3] := by
    rcases hchoices3 with hgood | hbad
    · exact hgood
    · obtain ⟨_hw3,hm3⟩ := ForwardPrefix.late_prefix_mem (t-2) R3 e3 h3 (by omega)
      unfold Agent124.Forward.Mem at hm3
      rw [hbad,missing_fifteen_seventeen_nine] at hm3
      exact False.elim (Bool.false_ne_true hm3)
  have h30 := (three_values _ 3 7 3 hp3old).1
  have ha3 := canonical_admissible _ _ _ h3
  have hc3 := small_head_carry (columnSum e3 R3) R3 ha3 (by omega)
  have heq3 : R3=R := by simpa only [hc3,Nat.add_zero] using hwidth3
  subst R3
  obtain ⟨e12,R12,h12,hR12,hmem12,hwidth12,h123⟩ :=
    previous_three (t-2) R 3 7 3 e3 (by omega) h3 hp3old
  rw [show (t-2)-1=t-3 by omega] at h12
  have hchoices12 := of_decide_eq_true ((List.all_eq_true.mp checked_three) _ hmem12)
  have hp12 : wordPrefix (columnSum e12 R12) 3=[12,13,9] := by
    rcases hchoices12 with hbad | hgood
    · obtain ⟨_hw12,hm12⟩ := ForwardPrefix.late_prefix_mem (t-3) R12 e12 h12 (by omega)
      unfold Agent124.Forward.Mem at hm12
      rw [hbad,missing_one_thirteen_eleven] at hm12
      exact False.elim (Bool.false_ne_true hm12)
    · exact hgood
  have h120 := (three_values _ 12 13 9 hp12).1
  have ha12 := canonical_admissible _ _ _ h12
  have hc12 := large_head_carry (columnSum e12 R12) R12 ha12 (by omega)
  have hRplus : R12+1=R := by simpa only [hc12] using hwidth12
  have heq12 : R12=R-1 := by omega
  subst R12
  exact ⟨e6,e3,e12,h6,h3,h12,hR12,hc6,hc3,hc12,hp6,hp3old,hp12,h6q,h36,h123⟩

#print axioms thirteen_eight_correlated_third
#print axioms actual_thirteen_eight_older_history
end Actual196NongrowthThirteenEightHistory
