import P196.Actual196SmallPairPredecessors
import P196.Direct196Overflow.ForwardPrefix
import P196.Agent117P2641.Agent124FastPred

/-!
Correlated predecessors of the actual nongrowing [9,5] row whose next
second coefficient is10. The same canonical [4,12] predecessor is kept.
Before it, the nongrowing [2,6] branch has a genuine [1,3] predecessor;
the two growing alternatives [13,8] and [13,17] remain explicit.
W3 is used only on the actual older row at absolute time at least100.
This is a necessary restriction, not a complete nongrowth exclusion.
Strict compilation, replay, and axiom audit remain pending.
-/
namespace Actual196NongrowthNineFiveHistory
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem two_values (q : Nat → Nat) (a b : Nat)
    (hp : wordPrefix q 2=[a,b]) : q 0=a ∧ q 1=b := by
  have h := (prefix_two q).symm.trans hp
  simpa using h

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3=[q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem checked_nine_five :
    (pred2 [9,5]).all (fun w => decide (w=[4,12]))=true := by
  decide +kernel

private theorem checked_four_twelve :
    (pred2 [4,12]).all
      (fun w => decide (w=[2,6] ∨ w=[13,8] ∨ w=[13,17]))=true := by
  decide +kernel

private theorem checked_two_six :
    (pred2 [2,6]).all
      (fun w => decide (w=[1,3] ∨ w=[11,4] ∨ w=[11,13]))=true := by
  decide +kernel

private theorem missing_eleven_four :
    ∀ c : Fin 19, c.val≠9 → c.val<13 →
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [11,4,c.val])=none := by
  decide +kernel

private theorem missing_eleven_thirteen :
    ∀ c : Fin 19,
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [11,13,c.val])=none := by
  decide +kernel

private theorem guarded_eleven_four (q : Nat → Nat)
    (h0 : q 0=11) (h1 : q 1=4) (h2 : q 2≤18)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    q 2=9 ∨ 13≤q 2 := by
  by_contra h
  have hne : q 2≠9 := by omega
  have hlt : q 2<13 := by omega
  have hmissing := missing_eleven_four ⟨q 2,by omega⟩ hne hlt
  unfold Agent124.Forward.Mem at hmem
  rw [prefix_three,h0,h1,hmissing] at hmem
  exact Bool.false_ne_true hmem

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

private theorem previous_pair (t L A B : Nat) (d : Nat → Nat)
    (ht : 100≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[A,B]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      28≤K ∧
      wordPrefix (columnSum e K) 2 ∈ pred2 [A,B] ∧
      K+carry (columnSum e K) K=L ∧
      ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  have hL := Actual196SmallPairPredecessors.canonical_late_width
    t L d (by omega) hcan
  have hK := Actual196SmallPairPredecessors.canonical_late_width
    (t-1) K e (by omega) he
  have ha := canonical_admissible _ _ _ he
  obtain ⟨h0,h1⟩ := two_values (columnSum d L) A B hp
  have hactual := actual_longCompatible (columnSum e K) K 2 ha
    (by decide) (by omega)
  have himage : wordPrefix (nextColumns (columnSum e K) K) 2=[A,B] := by
    rw [prefix_two,hcols 0 (by omega),hcols 1 (by omega),h0,h1]
  rw [himage] at hactual
  have hmem := longCompatible_mem_pred2 hactual
  have hb := carry_bounded (columnSum e K) K ha.2.2.1 K (Nat.le_refl K)
  have hsum : K+carry (columnSum e K) K=L := by
    by_cases hz : carry (columnSum e K) K=0
    · simpa only [nextWidth,hz,if_true,Nat.add_zero] using hwidth
    · have ho : carry (columnSum e K) K=1 := by omega
      simpa only [nextWidth,ho,Nat.one_ne_zero,if_false] using hwidth
  exact ⟨e,K,he,hK,hmem,hsum,hcols⟩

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

private theorem eleven_four_image_third_lower
    (r : Nat → Nat) (R : Nat)
    (ha : Admissible R r) (hR : 3≤R) (hc : carry r R=1)
    (h0 : r 0=11) (h1 : r 1=4) (h2 : r 2=9 ∨ 13≤r 2)
    (hn : nextColumns r R 1=6) : 8≤nextColumns r R 2 := by
  have hl1 : carry r 1=1 := by
    change (r 0+0)/10=1
    rw [h0]
  have hl2 : carry r 2=0 := by
    change (r 1+carry r 1)/10=0
    rw [h1,hl1]
  have he1 := next_column_overflow_interior r R 1
    (by decide) (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd,Nat.reduceSub] at he1
  rw [hn,h0,h1,hl1,hl2,show R-1+1=R by omega,hc] at he1
  have hr1 : carry r (R-1)=0 := by omega
  have he2 := next_column_overflow_interior r R 2
    (by decide) (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd,Nat.reduceSub] at he2
  rw [h1,hl2,show R-2+1=R-1 by omega,hr1] at he2
  rcases h2 with hnine | hlarge
  · have hl3 : carry r 3=0 := by
      change (r 2+carry r 2)/10=0
      rw [hnine,hl2]
    rw [hnine,hl3] at he2
    omega
  · have hb2 := ha.2.2.1 2 (by omega)
    have hl3 : carry r 3=1 := by
      change (r 2+carry r 2)/10=1
      rw [hl2]
      omega
    have hd2 := (folded_carry_transition r R 2 (by omega) ha.2.2.2.1).2
    rw [show R-1-2=R-3 by omega] at hd2
    have hb3 := carry_bounded r R ha.2.2.1 (R-3) (by omega)
    have hr2 : carry r (R-2)=1 := by omega
    rw [hl3,hr2] at he2
    omega

private theorem four_twelve_image_third_lower
    (u : Nat → Nat) (K : Nat)
    (ha : Admissible K u) (hK : 3≤K) (hc : carry u K=0)
    (h0 : u 0=4) (h1 : u 1=12) (h2 : 16≤u 2)
    (hn : nextColumns u K 1=5) : 13≤nextColumns u K 2 := by
  have hl1 : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [h0]
  have hl2 : carry u 2=1 := by
    change (u 1+carry u 1)/10=1
    rw [h1,hl1]
  have hb := carry_bounded u K ha.2.2.1 (K-2) (by omega)
  have hd1 := (folded_carry_transition u K 1 (by omega) ha.2.2.2.1).2
  rw [h1,show K-1-1=K-2 by omega] at hd1
  have hr1 : carry u (K-1)=1 := by omega
  have he1 := next_column_no_overflow u K 1 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he1
  rw [hn,h1,hl1,hl2,hr1,show K-1-1=K-2 by omega] at he1
  have hr2 : carry u (K-2)=1 := by omega
  have hu2 := ha.2.2.1 2 (by omega)
  have hl3 : carry u 3=1 := by
    change (u 2+carry u 2)/10=1
    rw [hl2]
    omega
  have he2 := next_column_no_overflow u K 2 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he2
  rw [hl2,hl3,hr2,show K-1-2=K-3 by omega] at he2
  omega

theorem eleven_four_correlated_chain_impossible
    (r q u v : Nat → Nat) (R K : Nat)
    (hr : Admissible R r) (hq : Admissible K q)
    (hu : Admissible K u) (hv : Admissible K v)
    (hR : 3≤R) (hK : 3≤K)
    (hcr : carry r R=1) (hcq : carry q K=0)
    (hcu : carry u K=0) (hcv : carry v K=0)
    (hr0 : r 0=11) (hr1 : r 1=4) (hr2 : r 2=9 ∨ 13≤r 2)
    (hq0 : q 0=2) (hq1 : q 1=6)
    (hu0 : u 0=4) (hu1 : u 1=12)
    (hv0 : v 0=9) (hv1 : v 1=5)
    (hrq : ∀ i, i<K → nextColumns r R i=q i)
    (hqu : ∀ i, i<K → nextColumns q K i=u i)
    (huv : ∀ i, i<K → nextColumns u K i=v i)
    (hn : nextColumns v K 1=10) : False := by
  have hq2 := eleven_four_image_third_lower r R hr hR hcr hr0 hr1 hr2
    ((hrq 1 (by omega)).trans hq1)
  rw [hrq 2 (by omega)] at hq2
  have hqnext : nextColumns q K 1=2*q 1 := by
    rw [hqu 1 (by omega),hu1,hq1]
  have hqbound := small_second_double q K hq hK hcq (by omega) (by omega) hqnext
  rw [hqu 2 (by omega)] at hqbound
  have hu2 : 16≤u 2 := by omega
  have hv2 := four_twelve_image_third_lower u K hu hK hcu hu0 hu1 hu2
    ((huv 1 (by omega)).trans hv1)
  rw [huv 2 (by omega)] at hv2
  have hvnext : nextColumns v K 1=2*v 1 := by
    rw [hn,hv1]
  have hvbound := (small_second_double v K hv hK hcv (by omega) (by omega) hvnext).1
  omega

theorem actual_two_six_correlated_before
    (t K : Nat) (d u v : Nat → Nat)
    (ht : 101≤t) (hcan : Canonical (orbit 196 t) d K)
    (h0 : columnSum d K 0=2) (h1 : columnSum d K 1=6)
    (hu : Admissible K u) (hv : Admissible K v)
    (hcu : carry u K=0) (hcv : carry v K=0)
    (hu0 : u 0=4) (hu1 : u 1=12)
    (hv0 : v 0=9) (hv1 : v 1=5)
    (hdu : ∀ i, i<K → nextColumns (columnSum d K) K i=u i)
    (huv : ∀ i, i<K → nextColumns u K i=v i)
    (hn : nextColumns v K 1=10) :
    ∃ r : Nat → Nat,
      Canonical (orbit 196 (t-1)) r K ∧
      carry (columnSum r K) K=0 ∧
      wordPrefix (columnSum r K) 2=[1,3] ∧
      (∀ i, i<K → nextColumns (columnSum r K) K i=columnSum d K i) := by
  have hp : wordPrefix (columnSum d K) 2=[2,6] := by
    rw [prefix_two,h0,h1]
  have hK := Actual196SmallPairPredecessors.canonical_late_width t K d (by omega) hcan
  have hd := canonical_admissible _ _ _ hcan
  have hcd := small_head_carry (columnSum d K) K hd (by omega)
  obtain ⟨r,R,hr,hR,hmem,hwidth,hcols⟩ := previous_pair t K 2 6 d (by omega) hcan hp
  have hchoices := of_decide_eq_true ((List.all_eq_true.mp checked_two_six) _ hmem)
  have hra := canonical_admissible _ _ _ hr
  rcases hchoices with h13 | h114 | h1113
  · obtain ⟨hr0,_hr1⟩ := two_values (columnSum r R) 1 3 h13
    have hc := small_head_carry (columnSum r R) R hra (by omega)
    have hRK : R=K := by simpa only [hc,Nat.add_zero] using hwidth
    subst R
    exact ⟨r,hr,hc,h13,hcols⟩
  · obtain ⟨hr0,hr1⟩ := two_values (columnSum r R) 11 4 h114
    have hc := large_head_carry (columnSum r R) R hra (by omega)
    obtain ⟨_h3,hmem3⟩ := ForwardPrefix.late_prefix_mem (t-1) R r hr (by omega)
    have hr2 := guarded_eleven_four (columnSum r R) hr0 hr1
      (hra.2.2.1 2 (by omega)) hmem3
    exact False.elim (eleven_four_correlated_chain_impossible
      (columnSum r R) (columnSum d K) u v R K hra hd hu hv
      (by omega) (by omega) hc hcd hcu hcv hr0 hr1 hr2 h0 h1
      hu0 hu1 hv0 hv1 hcols hdu huv hn)
  · obtain ⟨hr0,hr1⟩ := two_values (columnSum r R) 11 13 h1113
    obtain ⟨_h3,hmem3⟩ := ForwardPrefix.late_prefix_mem (t-1) R r hr (by omega)
    have hmissing := missing_eleven_thirteen
      ⟨columnSum r R 2,by have hb := hra.2.2.1 2 (by omega); omega⟩
    unfold Agent124.Forward.Mem at hmem3
    rw [prefix_three,hr0,hr1,hmissing] at hmem3
    exact False.elim (Bool.false_ne_true hmem3)

/-- A necessary restriction on the same actual [9,5] row and its
successive genuine predecessors. Both growing alternatives are retained. -/
theorem actual_nine_five_correlated_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 103≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[9,5])
    (hc : carry (columnSum d L) L=0)
    (hn : nextColumns (columnSum d L) L 1=10) :
    ∃ (u q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-1)) u L ∧
      Canonical (orbit 196 (t-2)) q R ∧ 28≤R ∧
      carry (columnSum u L) L=0 ∧
      wordPrefix (columnSum u L) 2=[4,12] ∧
      (∀ i, i<L → nextColumns (columnSum u L) L i=columnSum d L i) ∧
      (∀ i, i<L → nextColumns (columnSum q R) R i=columnSum u L i) ∧
      ((R=L ∧ carry (columnSum q R) R=0 ∧
        wordPrefix (columnSum q R) 2=[2,6] ∧
        ∃ r : Nat → Nat,
          Canonical (orbit 196 (t-3)) r L ∧
          carry (columnSum r L) L=0 ∧
          wordPrefix (columnSum r L) 2=[1,3] ∧
          ∀ i, i<L → nextColumns (columnSum r L) L i=columnSum q R i) ∨
       (R+1=L ∧ carry (columnSum q R) R=1 ∧
        (wordPrefix (columnSum q R) 2=[13,8] ∨
          wordPrefix (columnSum q R) 2=[13,17]))) := by
  obtain ⟨u,U,hu,_hU,hmem,hwidth,hud⟩ :=
    previous_pair t L 9 5 d (by omega) hcan hp
  have hup := of_decide_eq_true
    ((List.all_eq_true.mp checked_nine_five) _ hmem)
  obtain ⟨hu0,hu1⟩ := two_values (columnSum u U) 4 12 hup
  have hua := canonical_admissible _ _ _ hu
  have huc := small_head_carry (columnSum u U) U hua (by omega)
  have hUL : U=L := by simpa only [huc,Nat.add_zero] using hwidth
  subst U
  obtain ⟨q,R,hq,hR,hqmem,hqwidth,hqu⟩ :=
    previous_pair (t-1) L 4 12 u (by omega) hu hup
  rw [show (t-1)-1=t-2 by omega] at hq
  have hchoices := of_decide_eq_true
    ((List.all_eq_true.mp checked_four_twelve) _ hqmem)
  have hqa := canonical_admissible _ _ _ hq
  have hda := canonical_admissible _ _ _ hcan
  obtain ⟨hd0,hd1⟩ := two_values (columnSum d L) 9 5 hp
  rcases hchoices with h26 | h138 | h1317
  · obtain ⟨hq0,hq1⟩ := two_values (columnSum q R) 2 6 h26
    have hqc := small_head_carry (columnSum q R) R hqa (by omega)
    have hRL : R=L := by simpa only [hqc,Nat.add_zero] using hqwidth
    subst R
    obtain ⟨r,hr,hrc,hrp,hrq⟩ :=
      actual_two_six_correlated_before (t-2) L q
        (columnSum u L) (columnSum d L)
        (by omega) hq hq0 hq1 hua hda huc hc hu0 hu1 hd0 hd1 hqu hud hn
    rw [show (t-2)-1=t-3 by omega] at hr
    exact ⟨u,q,L,hu,hq,hR,huc,hup,hud,hqu,
      Or.inl ⟨rfl,hqc,h26,r,hr,hrc,hrp,hrq⟩⟩
  · obtain ⟨hq0,_hq1⟩ := two_values (columnSum q R) 13 8 h138
    have hqc := large_head_carry (columnSum q R) R hqa (by omega)
    have hRL : R+1=L := by simpa only [hqc] using hqwidth
    exact ⟨u,q,R,hu,hq,hR,huc,hup,hud,hqu,
      Or.inr ⟨hRL,hqc,Or.inl h138⟩⟩
  · obtain ⟨hq0,_hq1⟩ := two_values (columnSum q R) 13 17 h1317
    have hqc := large_head_carry (columnSum q R) R hqa (by omega)
    have hRL : R+1=L := by simpa only [hqc] using hqwidth
    exact ⟨u,q,R,hu,hq,hR,huc,hup,hud,hqu,
      Or.inr ⟨hRL,hqc,Or.inr h1317⟩⟩

#print axioms eleven_four_correlated_chain_impossible
#print axioms actual_two_six_correlated_before
#print axioms actual_nine_five_correlated_history
end Actual196NongrowthNineFiveHistory
