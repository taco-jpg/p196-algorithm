import Std

/-!
SOURCE_ONLY_NATIVE_PENDING.
Two consecutive columns of the SAME retained SourceNine chain force exactly
one of the J and I reverse-seventh ports to be one. The zero-zero case
contradicts the SAME U -> T eighth emission; the one-one case already
contradicts its seventh reverse transition. No inverse census is evaluated.
-/
namespace Actual196SourceNineE8ReversePairScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem two_bit_pair_cases (b c : Nat) (hb : b<2) (hc : c<2) :
    b+c=1 ∨ (b=0 ∧ c=0) ∨ (b=1 ∧ c=1) := by
  omega

private theorem small_input_quotient (x r : Nat)
    (hx : x≤8) (hr : r≤1) : (x+r)/10=0 := by
  omega

private theorem large_input_quotient (x r : Nat)
    (hlo : 10≤x) (hhi : x≤18) (hr : r≤1) :
    (x+r)/10=1 := by
  omega

private theorem nine_input_quotient (r : Nat) (hr : r≤1) :
    (9+r)/10=r := by
  have hcases : r=0 ∨ r=1 := by omega
  rcases hcases with rfl | rfl <;> decide

private theorem small_input_residue (x r : Nat)
    (h : x+r<10) : (x+r)%10=x+r := by
  omega

private theorem zero_wv_columns (w v nq nw : Nat)
    (hnq : nq≤1) (hnw : nw≤1)
    (hW : w=(2+1)%10+3+(2+nq)/10)
    (hV : v=w%10+8+(w+nw)/10) :
    w=6 ∧ v=14 := by
  have hq := small_input_quotient 2 nq (by decide) hnq
  have hw : w=6 := by
    simpa only [hq, Nat.reduceAdd, Nat.reduceMod, Nat.add_zero] using hW
  have hr := small_input_quotient 6 nw (by decide) hnw
  have hv : v=14 := by
    simpa only [hw, hr, Nat.reduceMod, Nat.reduceAdd, Nat.add_zero] using hV
  exact ⟨hw, hv⟩

private theorem one_wv_columns (w v nq nw : Nat)
    (hnq : nq≤1) (hnw : nw≤1)
    (hW : w=(5+1)%10+3+(5+nq)/10)
    (hV : v=w%10+8+(w+nw)/10) :
    w=9 ∧ v=17+nw := by
  have hq := small_input_quotient 5 nq (by decide) hnq
  have hw : w=9 := by
    simpa only [hq, Nat.reduceAdd, Nat.reduceMod, Nat.add_zero] using hW
  have hr := nine_input_quotient nw hnw
  have hv : v=17+nw := by
    simpa only [hw, hr, Nat.reduceMod, Nat.reduceAdd] using hV
  exact ⟨hw, hv⟩

private theorem zero_seventh_seed (i zj zi : Nat)
    (hzj : zj≤1) (hzi : zi≤1)
    (hJ : (9+zj)/10=0)
    (hI : i=(9+1)%10+(9+zj)%10)
    (hR : (i+zi)/10=0) :
    zj=0 ∧ i=9 ∧ zi=0 := by
  have hj0 : zj=0 := (nine_input_quotient zj hzj).symm.trans hJ
  have hi9 : i=9 := by
    simpa only [hj0, Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] using hI
  have hr : (9+zi)/10=0 := by
    simpa only [hi9] using hR
  have hz0 : zi=0 := (nine_input_quotient zi hzi).symm.trans hr
  exact ⟨hj0, hi9, hz0⟩

private theorem one_u_bounds (v u nw nv : Nat)
    (hnw : nw≤1) (hnv : nv≤1) (hv : v=17+nw)
    (hU : u=(v+1)%10+(v+nv)%10) :
    15≤u ∧ u≤18 := by
  have hlo : 17≤v := by omega
  have hhi : v≤18 := by omega
  have hleft : (v+1)%10=v+1-10 := by omega
  have hright : (v+nv)%10=v+nv-10 := by omega
  rw [hleft, hright] at hU
  constructor <;> omega

private theorem large_pair_contradiction (u t r n : Nat)
    (hlo : 15≤u) (hhi : u≤18) (hr : r≤1)
    (hT : t=u%10+(u+r)%10)
    (hR : (t+n)/10=0) : False := by
  have hleft : u%10=u-10 := by omega
  have hright : (u+r)%10=u+r-10 := by omega
  rw [hleft, hright] at hT
  have ht : 10≤t := by omega
  omega

private theorem zero_u_seventh_bounds (u zv vl : Nat)
    (hzv : zv≤1) (hvl : vl≤1)
    (hU : u=(8+(14+vl)/10)%10+(8+zv)%10) :
    15≤u ∧ u≤18 := by
  have hv := large_input_quotient 14 vl (by decide) (by decide) hvl
  have hz := small_input_residue 8 zv (by omega)
  rw [hv, hz] at hU
  simp only [Nat.reduceAdd, Nat.reduceMod] at hU
  constructor <;> omega

private theorem zero_zero_impossible
    (i6 q6 w6 v6 u6 t6 i7 q7 w7 v7 u7 t7 : Nat)
    (nq nw nv nu nt zj zi zq zw zv zu zt : Nat)
    (il6 ql6 wl6 vl6 : Nat)
    (hnq : nq≤1) (hnw : nw≤1) (hnu : nu≤1) (hnt : nt≤1)
    (hzj : zj≤1) (hzi : zi≤1) (hzq : zq≤1) (hzw : zw≤1)
    (hzv : zv≤1) (hzu : zu≤1)
    (hil6 : il6≤1) (hql6 : ql6≤1) (hwl6 : wl6≤1) (hvl6 : vl6≤1)
    (hI6 : i6=1) (hQ6 : q6=2*i6)
    (hW6 : w6=(q6+1)%10+3+(q6+nq)/10)
    (hV6 : v6=w6%10+8+(w6+nw)/10)
    (hU6 : u6=(v6+1)%10+(v6+nv)%10)
    (hT6 : t6=u6%10+(u6+nu)%10)
    (hUr6 : (u6+nu)/10=1) (hTr6 : (t6+nt)/10=0)
    (hJr7 : (9+zj)/10=0)
    (hI7 : i7=(9+1)%10+(9+zj)%10)
    (hIr7 : (i7+zi)/10=0)
    (hQ7 : q7=(i7+(i6+il6)/10)%10+(i7+zi)%10)
    (hQr7 : (q7+zq)/10=nq)
    (hW7 : w7=(q7+(q6+ql6)/10)%10+(q6+nq)%10)
    (hWr7 : (w7+zw)/10=nw)
    (hV7 : v7=(w7+(w6+wl6)/10)%10+(w6+nw)%10)
    (hVr7 : (v7+zv)/10=nv)
    (hU7 : u7=(v7+(v6+vl6)/10)%10+(v7+zv)%10)
    (hT7 : t7=(u7+u6/10)%10+(u7+zu)%10)
    (hTr7 : (t7+zt)/10=nt) : False := by
  have hq6 : q6=2 := by
    simpa only [hI6, Nat.reduceMul] using hQ6
  have hwv : w6=6 ∧ v6=14 :=
    zero_wv_columns w6 v6 nq nw hnq hnw
      (by simpa only [hq6] using hW6) hV6
  have hseed : zj=0 ∧ i7=9 ∧ zi=0 :=
    zero_seventh_seed i7 zj zi hzj hzi hJr7 hI7 hIr7
  have hilo7 : (i6+il6)/10=0 := by
    simpa only [hI6] using small_input_quotient 1 il6 (by decide) hil6
  have hq7 : q7=18 := by
    simpa only [hseed.2.1, hseed.2.2, hilo7, Nat.add_zero,
      Nat.reduceMod, Nat.reduceAdd] using hQ7
  have hnq1 : nq=1 := by
    have hq : (q7+zq)/10=1 := by
      simpa only [hq7] using
        large_input_quotient 18 zq (by decide) (by decide) hzq
    exact hQr7.symm.trans hq
  have hqlo7 : (q6+ql6)/10=0 := by
    simpa only [hq6] using small_input_quotient 2 ql6 (by decide) hql6
  have hw7 : w7=11 := by
    rw [hqlo7] at hW7
    simpa only [hq7, hq6, hnq1, Nat.add_zero,
      Nat.reduceAdd, Nat.reduceMod] using hW7
  have hnw1 : nw=1 := by
    have hw : (w7+zw)/10=1 := by
      simpa only [hw7] using
        large_input_quotient 11 zw (by decide) (by decide) hzw
    exact hWr7.symm.trans hw
  have hwlo7 : (w6+wl6)/10=0 := by
    simpa only [hwv.1] using small_input_quotient 6 wl6 (by decide) hwl6
  have hv7 : v7=8 := by
    rw [hwlo7] at hV7
    simpa only [hw7, hwv.1, hnw1, Nat.add_zero,
      Nat.reduceAdd, Nat.reduceMod] using hV7
  have hnv0 : nv=0 := by
    have hv : (v7+zv)/10=0 := by
      simpa only [hv7] using small_input_quotient 8 zv (by decide) hzv
    exact hVr7.symm.trans hv
  have hu6 : u6=9 := by
    simpa only [hwv.2, hnv0, Nat.add_zero,
      Nat.reduceAdd, Nat.reduceMod] using hU6
  have hnu1 : nu=1 := by
    have hu : (9+nu)/10=1 := by
      simpa only [hu6] using hUr6
    exact (nine_input_quotient nu hnu).symm.trans hu
  have ht6 : t6=9 := by
    simpa only [hu6, hnu1, Nat.reduceAdd, Nat.reduceMod, Nat.add_zero] using hT6
  have hnt0 : nt=0 := by
    have ht : (9+nt)/10=0 := by
      simpa only [ht6] using hTr6
    exact (nine_input_quotient nt hnt).symm.trans ht
  have hu7 : 15≤u7 ∧ u7≤18 :=
    zero_u_seventh_bounds u7 zv vl6 hzv hvl6
      (by simpa only [hv7, hwv.2] using hU7)
  have ht7 : t7=u7%10+(u7+zu)%10 := by
    simpa only [hu6, Nat.reduceDiv, Nat.add_zero] using hT7
  have htr7 : (t7+zt)/10=0 := by
    simpa only [hnt0] using hTr7
  exact large_pair_contradiction u7 t7 zu zt hu7.1 hu7.2 hzu ht7 htr7

private theorem one_one_impossible
    (i6 q6 w6 v6 u6 t6 nq nw nv nu nt : Nat)
    (hnq : nq≤1) (hnw : nw≤1) (hnv : nv≤1) (hnu : nu≤1)
    (hI6 : i6=2) (hQ6 : q6=2*i6+1)
    (hW6 : w6=(q6+1)%10+3+(q6+nq)/10)
    (hV6 : v6=w6%10+8+(w6+nw)/10)
    (hU6 : u6=(v6+1)%10+(v6+nv)%10)
    (hT6 : t6=u6%10+(u6+nu)%10)
    (hTr6 : (t6+nt)/10=0) : False := by
  have hq6 : q6=5 := by
    simpa only [hI6, Nat.reduceMul, Nat.reduceAdd] using hQ6
  have hwv : w6=9 ∧ v6=17+nw :=
    one_wv_columns w6 v6 nq nw hnq hnw
      (by simpa only [hq6] using hW6) hV6
  have hu := one_u_bounds v6 u6 nw nv hnw hnv hwv.2 hU6
  exact large_pair_contradiction u6 t6 nu nt hu.1 hu.2 hnu hT6 hTr6

theorem later_reverse_pair_sum_one
    (i6 q6 w6 v6 u6 t6 i7 q7 w7 v7 u7 t7 : Nat)
    (b c nq nw nv nu nt zj zi zq zw zv zu zt : Nat)
    (il6 ql6 wl6 vl6 : Nat)
    (hb : b<2) (hc : c<2)
    (hnq : nq<2) (hnw : nw<2) (hnv : nv<2) (hnu : nu<2) (hnt : nt<2)
    (hzj : zj<2) (hzi : zi<2) (hzq : zq<2) (hzw : zw<2)
    (hzv : zv<2) (hzu : zu<2) (hzt : zt<2)
    (hil6 : il6≤1) (hql6 : ql6≤1) (hwl6 : wl6≤1) (hvl6 : vl6≤1)
    (hI6 : i6=1+b) (hQ6 : q6=2*i6+c)
    (hW6 : w6=(q6+1)%10+3+(q6+nq)/10)
    (hV6 : v6=w6%10+8+(w6+nw)/10)
    (hU6 : u6=(v6+1)%10+(v6+nv)%10)
    (hT6 : t6=u6%10+(u6+nu)%10)
    (hUr6 : (u6+nu)/10=1) (hTr6 : (t6+nt)/10=0)
    (hJr7 : (9+zj)/10=b)
    (hI7 : i7=(9+1)%10+(9+zj)%10)
    (hIr7 : (i7+zi)/10=c)
    (hQ7 : q7=(i7+(i6+il6)/10)%10+(i7+zi)%10)
    (hQr7 : (q7+zq)/10=nq)
    (hW7 : w7=(q7+(q6+ql6)/10)%10+(q6+nq)%10)
    (hWr7 : (w7+zw)/10=nw)
    (hV7 : v7=(w7+(w6+wl6)/10)%10+(w6+nw)%10)
    (hVr7 : (v7+zv)/10=nv)
    (hU7 : u7=(v7+(v6+vl6)/10)%10+(v7+zv)%10)
    (hUr7 : (u7+zu)/10=nu)
    (hT7 : t7=(u7+u6/10)%10+(u7+zu)%10)
    (hTr7 : (t7+zt)/10=nt) : b+c=1 := by
  have _retained_hzt := hzt
  have _retained_hUr7 := hUr7
  rcases two_bit_pair_cases b c hb hc with hsum | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsum
  · exact False.elim
      (zero_zero_impossible i6 q6 w6 v6 u6 t6 i7 q7 w7 v7 u7 t7
        nq nw nv nu nt zj zi zq zw zv zu zt il6 ql6 wl6 vl6
        (Nat.le_of_lt_succ hnq) (Nat.le_of_lt_succ hnw)
        (Nat.le_of_lt_succ hnu) (Nat.le_of_lt_succ hnt)
        (Nat.le_of_lt_succ hzj) (Nat.le_of_lt_succ hzi)
        (Nat.le_of_lt_succ hzq) (Nat.le_of_lt_succ hzw)
        (Nat.le_of_lt_succ hzv) (Nat.le_of_lt_succ hzu)
        hil6 hql6 hwl6 hvl6
        (by simpa only [Nat.add_zero] using hI6)
        (by simpa only [Nat.add_zero] using hQ6)
        hW6 hV6 hU6 hT6 hUr6 hTr6 hJr7 hI7 hIr7 hQ7 hQr7
        hW7 hWr7 hV7 hVr7 hU7 hT7 hTr7)
  · exact False.elim
      (one_one_impossible i6 q6 w6 v6 u6 t6 nq nw nv nu nt
        (Nat.le_of_lt_succ hnq) (Nat.le_of_lt_succ hnw)
        (Nat.le_of_lt_succ hnv) (Nat.le_of_lt_succ hnu)
        (by simpa only [Nat.reduceAdd] using hI6)
        hQ6 hW6 hV6 hU6 hT6 hTr6)

#print axioms later_reverse_pair_sum_one

end Actual196SourceNineE8ReversePairScalar
