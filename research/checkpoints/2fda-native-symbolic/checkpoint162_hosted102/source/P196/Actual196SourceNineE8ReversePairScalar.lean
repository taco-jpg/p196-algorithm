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
  have _retained_hnt := hnt
  have _retained_hzj := hzj
  have _retained_hzi := hzi
  have _retained_hzq := hzq
  have _retained_hzw := hzw
  have _retained_hzt := hzt
  have _retained_hUr7 := hUr7
  by_cases hsum : b+c=1
  · exact hsum
  · apply False.elim
    have hcases : (b=0 ∧ c=0) ∨ (b=1 ∧ c=1) := by omega
    rcases hcases with ⟨hB,hC⟩ | ⟨hB,hC⟩
    · have hi6 : i6=1 := by omega
      have hq6 : q6=2 := by omega
      have hw6 : w6=6 := by omega
      have hv6 : v6=14 := by omega
      have hzj0 : zj=0 := by omega
      have hi7 : i7=9 := by omega
      have hzi0 : zi=0 := by omega
      have hilo7 : (i6+il6)/10=0 := by omega
      have hq7 : q7=18 := by omega
      have hnq1 : nq=1 := by omega
      have hqlo7 : (q6+ql6)/10=0 := by omega
      have hw7 : w7=11 := by omega
      have hnw1 : nw=1 := by omega
      have hwlo7 : (w6+wl6)/10=0 := by omega
      have hv7 : v7=8 := by omega
      have hnv0 : nv=0 := by omega
      have hu6 : u6=9 := by omega
      have hnu1 : nu=1 := by omega
      have ht6 : t6=9 := by omega
      have hnt0 : nt=0 := by omega
      have hvlo7 : (v6+vl6)/10=1 := by omega
      have hu7 : u7=17+zv := by omega
      have hulo7 : u6/10=0 := by omega
      have ht7 : 14≤t7 := by omega
      omega
    · have hi6 : i6=2 := by omega
      have hq6 : q6=5 := by omega
      have hw6 : w6=9 := by omega
      have hv6 : 17≤v6 ∧ v6≤18 := by omega
      have hu6 : 15≤u6 ∧ u6≤18 := by
        rcases (show v6=17 ∨ v6=18 by omega) with hV | hV <;>
          rcases (show nv=0 ∨ nv=1 by omega) with hN | hN <;>
          rw [hU6,hV,hN] <;> decide +kernel
      have ht6 : 10≤t6 := by omega
      omega

#print axioms later_reverse_pair_sum_one

end Actual196SourceNineE8ReversePairScalar
