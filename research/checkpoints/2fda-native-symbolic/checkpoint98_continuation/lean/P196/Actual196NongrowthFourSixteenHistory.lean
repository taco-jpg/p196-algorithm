import P196.Actual196SmallPairPredecessors
import P196.Direct196Overflow.ForwardPrefix
import P196.Agent117P2641.Agent124FastPred

/-!
A necessary correlated predecessor restriction for the retained [1,3] route.
The older nongrowing [4,16] alternative is incompatible with the same
six successive physical rows. The two growing [18,3] and [18,12]
alternatives remain explicit. All coefficients after the inspected
columns remain unrestricted except for their inherited digit bounds.
Strict compilation, replay, and dependency audit remain pending.
-/
namespace Actual196NongrowthFourSixteenHistory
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

private theorem scalar_three_images
    (x y z w a p q b c : Nat)
    (hx : 8≤x) (_hx18 : x≤18) (ha : a≤1) (hp : p≤1) (hq : q≤1)
    (hzero : (x+a)/10=0)
    (hy : y+10*((x+1)/10)=2*x+1+a)
    (hb : b=(y+p)/10)
    (hz : z+10*((y+1)/10+1)=y+13+b)
    (hc : c=(z+q)/10)
    (hw : w+10*(z/10)=z+2+c) :
    4≤w ∧ w≤5 := by
  have hxcase : x=8 ∨ x=9 := by omega
  have hacase : a=0 ∨ a=1 := by omega
  have hpcase : p=0 ∨ p=1 := by omega
  have hqcase : q=0 ∨ q=1 := by omega
  rcases hxcase with rfl | rfl
  · rcases hacase with rfl | rfl
    · have hy17 : y=17 := by omega
      subst y
      have hb1 : b=1 := by
        rcases hpcase with rfl | rfl <;> simpa using hb
      have hz11 : z=11 := by omega
      subst z
      have hc1 : c=1 := by
        rcases hqcase with rfl | rfl <;> simpa using hc
      omega
    · have hy18 : y=18 := by omega
      subst y
      have hb1 : b=1 := by
        rcases hpcase with rfl | rfl <;> simpa using hb
      have hz12 : z=12 := by omega
      subst z
      have hc1 : c=1 := by
        rcases hqcase with rfl | rfl <;> simpa using hc
      omega
  · rcases hacase with rfl | rfl
    · have hy9 : y=9 := by omega
      subst y
      rcases hpcase with rfl | rfl
      · have hb0 : b=0 := by simpa using hb
        have hz2 : z=2 := by omega
        subst z
        have hc0 : c=0 := hc.trans (Nat.div_eq_of_lt (by omega))
        omega
      · have hb1 : b=1 := by simpa using hb
        have hz3 : z=3 := by omega
        subst z
        have hc0 : c=0 := hc.trans (Nat.div_eq_of_lt (by omega))
        omega
    · simp at hzero

/-- Same-row small second doubling bounds the third input and its image. -/
theorem small_second_double
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3≤K)
    (hc : carry q K=0) (h0 : q 0≤9) (h1 : q 1≤9)
    (hn : nextColumns q K 1=2*q 1) :
    q 2≤9 ∧ 2*q 2≤nextColumns q K 2 := by
  have hl1 : carry q 1=0 := by
    change (q 0+0)/10=0
    exact Nat.div_eq_of_lt (by omega)
  have hl2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [hl1]
    exact Nat.div_eq_of_lt (by omega)
  have hb1 := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hb2 := carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have he1 := next_column_no_overflow q K 1 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he1
  rw [hn,hl1,hl2,show K-1-1=K-2 by omega] at he1
  have hr2 : carry q (K-2)=0 := by omega
  have hd := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hr2,show K-1-2=K-3 by omega] at hd
  have hthird : q 2≤9 := by omega
  have hl3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [hl2]
    exact Nat.div_eq_of_lt (by omega)
  have he2 := next_column_no_overflow q K 2 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he2
  rw [hl2,hl3,hr2,show K-1-2=K-3 by omega] at he2
  exact ⟨hthird,by omega⟩

/-- The same [4,12] row with a third coefficient at least16
emits a third coefficient at least13. -/
theorem four_twelve_third_lower
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3≤K) (hc : carry q K=0)
    (h0 : q 0=4) (h1 : q 1=12) (h2 : 16≤q 2)
    (hn : nextColumns q K 1=5) : 13≤nextColumns q K 2 := by
  have hl1 : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [h0]
  have hl2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [h1,hl1]
  have hb1 := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hb2 := carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have he1 := next_column_no_overflow q K 1 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he1
  rw [hn,h1,hl1,hl2,show K-1-1=K-2 by omega] at he1
  have hr2 : carry q (K-2)=1 := by omega
  have hq2 := ha.2.2.1 2 (by omega)
  have hl3 : carry q 3=1 := by
    change (q 2+carry q 2)/10=1
    rw [hl2]
    omega
  have he2 := next_column_no_overflow q K 2 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he2
  rw [hl2,hl3,hr2,show K-1-2=K-3 by omega] at he2
  omega

/-- Three consecutive, correlated images turn an admissible [4,16]
third coefficient at least8 into a [1,3] third coefficient at least4. -/
theorem four_sixteen_three_images
    (r u v w : Nat → Nat) (R U V W : Nat)
    (hr : Admissible R r) (hu : Admissible U u) (hv : Admissible V v)
    (hR : 3≤R) (hU : 3≤U) (hV : 3≤V) (hW : 3≤W)
    (hrc : carry r R=0) (huc : carry u U=1) (hvc : carry v V=1)
    (hr0 : r 0=4) (hr1 : r 1=16) (hr2 : 8≤r 2)
    (hu0 : u 0=9) (hu1 : u 1=12)
    (hv0 : v 0=10) (hv1 : v 1=2) (hw1 : w 1=3)
    (hru : ∀ i, i<U → nextColumns r R i=u i)
    (huv : ∀ i, i<V → nextColumns u U i=v i)
    (hvw : ∀ i, i<W → nextColumns v V i=w i) :
    4≤w 2 ∧ w 2≤5 := by
  have hrl1 : carry r 1=0 := by
    change (r 0+0)/10=0
    rw [hr0]
  have hrl2 : carry r 2=1 := by
    change (r 1+carry r 1)/10=1
    rw [hr1,hrl1]
  have hul1 : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hu0]
  have hul2 : carry u 2=1 := by
    change (u 1+carry u 1)/10=1
    rw [hu1,hul1]
  have hvl1 : carry v 1=1 := by
    change (v 0+0)/10=1
    rw [hv0]
  have hvl2 : carry v 2=0 := by
    change (v 1+carry v 1)/10=0
    rw [hv1,hvl1]
  have hrb1 := carry_bounded r R hr.2.2.1 (R-1) (by omega)
  have hrb2 := carry_bounded r R hr.2.2.1 (R-2) (by omega)
  have hre1 := next_column_no_overflow r R 1 (by omega) hr.2.2.2.1 hrc
  simp only [Nat.reduceAdd] at hre1
  rw [hru 1 (by omega),hu1,hr1,hrl1,hrl2,
    show R-1-1=R-2 by omega] at hre1
  have hrr2 : carry r (R-2)=0 := by omega
  have hue1 := next_column_overflow_interior u U 1 (by decide)
    (by omega) hu.2.2.2.1 huc
  simp only [Nat.reduceAdd,Nat.sub_self,Nat.sub_zero] at hue1
  rw [show U-1+1=U by omega,huv 1 (by omega),hv1,
    hu0,hu1,hul1,hul2,huc] at hue1
  have hur1 : carry u (U-1)=1 := by omega
  have hve1 := next_column_overflow_interior v V 1 (by decide)
    (by omega) hv.2.2.2.1 hvc
  simp only [Nat.reduceAdd,Nat.sub_self,Nat.sub_zero] at hve1
  rw [show V-1+1=V by omega,hvw 1 (by omega),hw1,
    hv0,hv1,hvl1,hvl2,hvc] at hve1
  have hvr1 : carry v (V-1)=0 := by omega
  have hrl3 : carry r 3=(r 2+1)/10 := by
    change (r 2+carry r 2)/10=(r 2+1)/10
    rw [hrl2]
  have hul3 : carry u 3=(u 2+1)/10 := by
    change (u 2+carry u 2)/10=(u 2+1)/10
    rw [hul2]
  have hvl3 : carry v 3=v 2/10 := by
    change (v 2+carry v 2)/10=v 2/10
    rw [hvl2,Nat.add_zero]
  have hre2 := next_column_no_overflow r R 2 (by omega) hr.2.2.2.1 hrc
  simp only [Nat.reduceAdd] at hre2
  rw [hru 2 (by omega),hrl2,hrl3,hrr2,
    show R-1-2=R-3 by omega] at hre2
  have hue2 := next_column_overflow_interior u U 2 (by decide)
    (by omega) hu.2.2.2.1 huc
  simp only [Nat.reduceAdd] at hue2
  rw [show U-2+1=U-1 by omega,huv 2 (by omega),hu1,
    hul2,hul3,hur1] at hue2
  have hve2 := next_column_overflow_interior v V 2 (by decide)
    (by omega) hv.2.2.2.1 hvc
  simp only [Nat.reduceAdd] at hve2
  rw [show V-2+1=V-1 by omega,hvw 2 (by omega),hv1,
    hvl2,hvl3,hvr1] at hve2
  have hrd := (folded_carry_transition r R 2 (by omega) hr.2.2.2.1).2
  rw [hrr2,show R-1-2=R-3 by omega] at hrd
  have hud := (folded_carry_transition u U 2 (by omega) hu.2.2.2.1).2
  rw [show U-1-2=U-3 by omega] at hud
  have hvd := (folded_carry_transition v V 2 (by omega) hv.2.2.2.1).2
  rw [show V-1-2=V-3 by omega] at hvd
  exact scalar_three_images (r 2) (u 2) (v 2) (w 2)
    (carry r (R-3)) (carry u (U-3)) (carry v (V-3))
    (carry u (U-2)) (carry v (V-2))
    hr2 (hr.2.2.1 2 (by omega))
    (carry_bounded r R hr.2.2.1 (R-3) (by omega))
    (carry_bounded u U hu.2.2.1 (U-3) (by omega))
    (carry_bounded v V hv.2.2.1 (V-3) (by omega))
    hrd.symm (by simpa only [Nat.add_zero] using hre2)
    hud (by omega) hvd (by simpa only [Nat.add_zero] using hve2)

/-- These are six consecutive rows, with their own low and high carries.
The relation contains no independent replacement for a shared row. -/
structure NineTwelveTail
    (U V W : Nat) (u v w s z k : Nat → Nat) : Prop where
  admissible_u : Admissible U u
  admissible_v : Admissible V v
  admissible_w : Admissible W w
  admissible_s : Admissible W s
  admissible_z : Admissible W z
  admissible_k : Admissible W k
  width_u : 3≤U
  width_v : 3≤V
  width_w : 3≤W
  grows_u : U+1=V
  grows_v : V+1=W
  exit_u : carry u U=1
  exit_v : carry v V=1
  exit_w : carry w W=0
  exit_s : carry s W=0
  exit_z : carry z W=0
  exit_k : carry k W=0
  prefix_u : wordPrefix u 2=[9,12]
  prefix_v : wordPrefix v 2=[10,2]
  prefix_w : wordPrefix w 2=[1,3]
  prefix_s : wordPrefix s 2=[2,6]
  prefix_z : wordPrefix z 2=[4,12]
  prefix_k : wordPrefix k 2=[9,5]
  columns_uv : ∀ i, i<V → nextColumns u U i=v i
  columns_vw : ∀ i, i<W → nextColumns v V i=w i
  columns_ws : ∀ i, i<W → nextColumns w W i=s i
  columns_sz : ∀ i, i<W → nextColumns s W i=z i
  columns_zk : ∀ i, i<W → nextColumns z W i=k i
  next_second : nextColumns k W 1=10

theorem four_sixteen_chain_impossible
    (R U V W : Nat) (r u v w s z k : Nat → Nat)
    (htail : NineTwelveTail U V W u v w s z k)
    (hr : Admissible R r) (hR : 3≤R) (hrc : carry r R=0)
    (hrp : wordPrefix r 2=[4,16]) (hr2 : 8≤r 2)
    (hru : ∀ i, i<U → nextColumns r R i=u i) : False := by
  obtain ⟨hr0,hr1⟩ := two_values r 4 16 hrp
  obtain ⟨hu0,hu1⟩ := two_values u 9 12 htail.prefix_u
  obtain ⟨hv0,hv1⟩ := two_values v 10 2 htail.prefix_v
  obtain ⟨hw0,hw1⟩ := two_values w 1 3 htail.prefix_w
  obtain ⟨hs0,hs1⟩ := two_values s 2 6 htail.prefix_s
  obtain ⟨hz0,hz1⟩ := two_values z 4 12 htail.prefix_z
  obtain ⟨hk0,hk1⟩ := two_values k 9 5 htail.prefix_k
  have hthird := four_sixteen_three_images r u v w R U V W
    hr htail.admissible_u htail.admissible_v hR
    htail.width_u htail.width_v htail.width_w
    hrc htail.exit_u htail.exit_v hr0 hr1 hr2 hu0 hu1 hv0 hv1 hw1
    hru htail.columns_uv htail.columns_vw
  have hws1 : nextColumns w W 1=2*w 1 := by
    rw [htail.columns_ws 1 (by have := htail.width_w; omega),hs1,hw1]
  have hsmallw := small_second_double w W htail.admissible_w
    htail.width_w htail.exit_w (by omega) (by omega) hws1
  rw [htail.columns_ws 2 (by have := htail.width_w; omega)] at hsmallw
  have hsz1 : nextColumns s W 1=2*s 1 := by
    rw [htail.columns_sz 1 (by have := htail.width_w; omega),hz1,hs1]
  have hsmalls := small_second_double s W htail.admissible_s
    htail.width_w htail.exit_s (by omega) (by omega) hsz1
  rw [htail.columns_sz 2 (by have := htail.width_w; omega)] at hsmalls
  have hzthird : 16≤z 2 := by omega
  have hzk1 : nextColumns z W 1=5 :=
    (htail.columns_zk 1 (by have := htail.width_w; omega)).trans hk1
  have hlarge := four_twelve_third_lower z W htail.admissible_z
    htail.width_w htail.exit_z hz0 hz1 hzthird hzk1
  rw [htail.columns_zk 2 (by have := htail.width_w; omega)] at hlarge
  have hkn : nextColumns k W 1=2*k 1 := by
    simpa only [hk1,Nat.reduceMul] using htail.next_second
  have hsmallk := small_second_double k W htail.admissible_k
    htail.width_w htail.exit_k (by omega) (by omega) hkn
  omega

private theorem checked_nine_twelve :
    (pred2 [9,12]).all
      (fun w => decide (w=[4,16] ∨ w=[18,3] ∨ w=[18,12]))=true := by
  decide +kernel

private theorem missing_four_sixteen_low :
    ∀ c : Fin 8,
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [4,16,c.val])=none := by
  decide +kernel

private theorem guarded_four_sixteen (q : Nat → Nat)
    (h0 : q 0=4) (h1 : q 1=16)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    8≤q 2 := by
  by_cases h : 8≤q 2
  · exact h
  · apply False.elim
    have hmissing := missing_four_sixteen_low ⟨q 2,by omega⟩
    unfold Agent124.Forward.Mem at hmem
    rw [prefix_three,h0,h1,hmissing] at hmem
    exact Bool.false_ne_true hmem

/-- The predecessor belongs to the same actual orbit. The following
six rows are preserved by their full-column links; only the nongrowing
[4,16] predecessor is removed. No arbitrary-row W3 premise is used. -/
theorem actual_nine_twelve_previous
    (t U V W : Nat) (d v w s z k : Nat → Nat)
    (ht : 101≤t) (hcan : Canonical (orbit 196 t) d U)
    (htail : NineTwelveTail U V W (columnSum d U) v w s z k) :
    ∃ (r : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-1)) r R ∧ 28≤R ∧ R+1=U ∧
      carry (columnSum r R) R=1 ∧
      (wordPrefix (columnSum r R) 2=[18,3] ∨
       wordPrefix (columnSum r R) 2=[18,12]) ∧
      ∀ i, i<U → nextColumns (columnSum r R) R i=columnSum d U i := by
  obtain ⟨r,R,hr,hR,hmem,hwidth,hcols⟩ :=
    previous_pair t U 9 12 d (by omega) hcan htail.prefix_u
  have hchoices := of_decide_eq_true
    ((List.all_eq_true.mp checked_nine_twelve) _ hmem)
  have hra := canonical_admissible _ _ _ hr
  rcases hchoices with h416 | h183 | h1812
  · obtain ⟨hr0,hr1⟩ := two_values (columnSum r R) 4 16 h416
    have hrc := small_head_carry (columnSum r R) R hra (by omega)
    obtain ⟨_h3,hmem3⟩ := ForwardPrefix.late_prefix_mem (t-1) R r hr (by omega)
    have hr2 := guarded_four_sixteen (columnSum r R) hr0 hr1 hmem3
    exact False.elim (four_sixteen_chain_impossible R U V W
      (columnSum r R) (columnSum d U) v w s z k htail hra
      (by omega) hrc h416 hr2 hcols)
  · obtain ⟨hr0,_hr1⟩ := two_values (columnSum r R) 18 3 h183
    have hrc := large_head_carry (columnSum r R) R hra (by omega)
    have hRU : R+1=U := by simpa only [hrc] using hwidth
    exact ⟨r,R,hr,hR,hRU,hrc,Or.inl h183,hcols⟩
  · obtain ⟨hr0,_hr1⟩ := two_values (columnSum r R) 18 12 h1812
    have hrc := large_head_carry (columnSum r R) R hra (by omega)
    have hRU : R+1=U := by simpa only [hrc] using hwidth
    exact ⟨r,R,hr,hR,hRU,hrc,Or.inr h1812,hcols⟩

#print axioms four_sixteen_chain_impossible
#print axioms actual_nine_twelve_previous
end Actual196NongrowthFourSixteenHistory
