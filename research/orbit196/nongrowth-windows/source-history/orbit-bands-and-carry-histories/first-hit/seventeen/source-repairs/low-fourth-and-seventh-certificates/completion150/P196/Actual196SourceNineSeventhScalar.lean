import Std

/-!
Scalar preparation for the SAME source-nine nongrowing history.
This module uses two consecutive columns of the eight retained forward maps.
It contains no actual-orbit entrance assumption and no orbit conclusion.
All expressions are ordinary natural-number quotient/remainder formulas.
Native verification has not started.
-/
namespace Actual196SourceNineSeventhScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem sixth_fifteen_patterns
    (j i q w v u nk nj ni nq nw nv nu : Nat)
    (hk : nk < 2) (hj : nj < 2) (hi : ni < 2)
    (hq : nq < 2) (hw : nw < 2) (hv : nv < 2) (hu : nu < 2)
    (hJ : j = 11+nk)
    (hI : i = (j+1)%10+(j+nj)%10)
    (hQ : q = (i+1)%10+(i+ni)%10)
    (hW : w = q%10+4+(q+nq)/10)
    (hV : v = w%10+6+(w+nw)/10)
    (hU : u = v%10+(v+nv)%10)
    (hVr : (v+nv)/10 = 1) (hUr : (u+nu)/10 = 1) :
    (j = 11 ∧ i = 3 ∧ q = 8 ∧ w = 12 ∧ v = 9 ∧ u = 9 ∧
      nk = 0 ∧ nj = 0 ∧ ni = 1 ∧ nv = 1 ∧ nu = 1) ∨
    (j = 12 ∧ i = 6 ∧ q = 13 ∧ w = 8 ∧ v = 14 ∧ u = 9 ∧
      nk = 1 ∧ nj = 1 ∧ ni = 0 ∧ nv = 1 ∧ nu = 1) ∨
    (j = 12 ∧ i = 6 ∧ q = 14 ∧ w = 9 ∧ v = 15+nw ∧
      u = 10+2*nw+nv ∧ nk = 1 ∧ nj = 1 ∧ ni = 1) := by
  have hkCases : nk = 0 ∨ nk = 1 := by omega
  have hjCases : nj = 0 ∨ nj = 1 := by omega
  have hiCases : ni = 0 ∨ ni = 1 := by omega
  have hqCases : nq = 0 ∨ nq = 1 := by omega
  have hwCases : nw = 0 ∨ nw = 1 := by omega
  rcases hkCases with rfl | rfl <;>
    rcases hjCases with rfl | rfl <;>
    rcases hiCases with rfl | rfl <;>
    rcases hqCases with rfl | rfl <;>
    rcases hwCases with rfl | rfl
  all_goals
    simp only [Nat.add_zero,Nat.zero_add,Nat.reduceAdd,
      Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod] at hJ
    subst j
    simp only [Nat.add_zero,Nat.zero_add,Nat.reduceAdd,
      Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod] at hI
    subst i
    simp only [Nat.add_zero,Nat.zero_add,Nat.reduceAdd,
      Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod] at hQ
    subst q
    simp only [Nat.add_zero,Nat.zero_add,Nat.reduceAdd,
      Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod] at hW
    subst w
    simp only [Nat.add_zero,Nat.zero_add,Nat.reduceAdd,
      Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod] at hV
    subst v
    subst u
    have hvCases : nv = 0 ∨ nv = 1 := by omega
    have huCases : nu = 0 ∨ nu = 1 := by omega
    rcases hvCases with rfl | rfl <;>
      rcases huCases with rfl | rfl <;>
      simp only [Nat.add_zero,Nat.zero_add,Nat.reduceAdd,
        Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod] at hVr hUr ⊢ <;>
      first | decide | omega

private theorem seventh_low_start_impossible
    (P K J np zk zj : Nat) (hp : np<2)
    (hKr : (K+zk)/10=0) (hJr : (J+zj)/10=0)
    (hPK : K=(P+1)%10+(15+np)%10)
    (hKJ : J=K%10+(K+zk)%10) : False := by
  have htail : (15+np)%10=5+np := by omega
  have hKmin : 5≤K := by omega
  have hKsmall : K<10 := by omega
  have hsumSmall : K+zk<10 := by omega
  rw [Nat.mod_eq_of_lt hKsmall,Nat.mod_eq_of_lt hsumSmall] at hKJ
  omega

private theorem seventh_high_start_or_zero
    (P K J I np zk zj : Nat)
    (hp : np<2) (hzk : zk<2) (hzj : zj<2)
    (hKr : (K+zk)/10=1) (hJr : (J+zj)/10=1)
    (hPK : K=(P+1)%10+(15+np)%10)
    (hKJ : J=K%10+(K+zk)%10)
    (hJI : I=(J+1)%10+(J+zj)%10) :
    K=15 ∨ I=0 := by
  have htail : (15+np)%10=5+np := by omega
  have hrem : (P+1)%10<10 := Nat.mod_lt _ (by decide)
  have hKmax : K≤15 := by omega
  by_cases hKfifteen : K=15
  · exact Or.inl hKfifteen
  · have hKsmall : K≤14 := by omega
    have hJsmall : J≤9 := by
      by_cases hKlow : K<10
      · have hKnine : K=9 := by omega
        have hzkOne : zk=1 := by omega
        simp only [hKnine,hzkOne,Nat.reduceAdd,Nat.reduceMod] at hKJ
        omega
      · have hKmod : K%10=K-10 := by omega
        have hsumMod : (K+zk)%10=K+zk-10 := by omega
        omega
    have hJnine : J=9 := by omega
    have hzjOne : zj=1 := by omega
    exact Or.inr (by
      simpa only [hJnine,hzjOne,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hJI)

private theorem seventh_fifteen_head
    (P np zp : Nat) (hP : P<19) (hp : np<2) (hzp : zp<2)
    (hPr : (P+zp)/10=np)
    (hPK : 15=(P+1)%10+(15+np)%10) :
    np=1 ∧ P=18 := by
  have htail : (15+np)%10=5+np := by omega
  have hrem : (P+1)%10<10 := Nat.mod_lt _ (by decide)
  have hnp : np=1 := by omega
  have hresidue : (P+1)%10=9 := by omega
  have hvalue : P=18 := by omega
  exact ⟨hnp,hvalue⟩

private theorem seventh_second_zero_impossible
    (Q W V U nq nw zq zw zv zu : Nat)
    (hQsmall : Q≤1) (hzq : zq<2) (hzw : zw<2)
    (hzv : zv<2) (hzu : zu<2)
    (hQr : (Q+zq)/10=nq) (hWr : (W+zw)/10=nw)
    (hQW : W=(Q+1)%10+(13+nq)%10)
    (hWV : V=W%10+(8+nw)%10)
    (hVU : U=(V+1)%10+(V+zv)%10)
    (hUr : (U+zu)/10=1) : False := by
  have hnq : nq=0 := by omega
  have hQmod : (Q+1)%10=Q+1 := Nat.mod_eq_of_lt (by omega)
  have hWvalue : W=Q+4 := by
    rw [hnq,hQmod] at hQW
    simp only [Nat.add_zero,Nat.reduceMod] at hQW
    omega
  have hWbounds : 4≤W ∧ W≤5 := by omega
  have hnw : nw=0 := by omega
  have hWmod : W%10=W := Nat.mod_eq_of_lt (by omega)
  have hVvalue : V=W+8 := by
    rw [hnw,hWmod] at hWV
    simpa only [Nat.add_zero,Nat.reduceMod] using hWV
  have hVbounds : 12≤V ∧ V≤13 := by omega
  have hleft : (V+1)%10=V-9 := by omega
  have hright : (V+zv)%10=V+zv-10 := by omega
  have hUmax : U≤8 := by omega
  omega

theorem source_nine_fifteen_seventh_scalar
    (j i q w v u np nk nj ni nq nw nv nu : Nat)
    (P K J I Q W V U zp zk zj zi zq zw zv zu : Nat)
    (hp : np < 2) (hk : nk < 2) (hj : nj < 2) (hi : ni < 2)
    (hq : nq < 2) (hw : nw < 2) (hv : nv < 2) (hu : nu < 2)
    (hPbound : P < 19) (hKbound : K < 19)
    (hJbound : J < 19) (hIbound : I < 19)
    (hQbound : Q < 19) (hWbound : W < 19)
    (hVbound : V < 19) (hUbound : U < 19)
    (hzp : zp < 2) (hzk : zk < 2) (hzj : zj < 2) (hzi : zi < 2)
    (hzq : zq < 2) (hzw : zw < 2) (hzv : zv < 2) (hzu : zu < 2)
    (hJ : j = 11+nk)
    (hI : i = (j+1)%10+(j+nj)%10)
    (hQ : q = (i+1)%10+(i+ni)%10)
    (hW : w = q%10+4+(q+nq)/10)
    (hV : v = w%10+6+(w+nw)/10)
    (hU : u = v%10+(v+nv)%10)
    (hVr : (v+nv)/10 = 1) (hUr : (u+nu)/10 = 1)
    (hPr7 : (P+zp)/10 = np)
    (hKr7 : (K+zk)/10 = nk)
    (hJr7 : (J+zj)/10 = nj)
    (hIr7 : (I+zi)/10 = ni)
    (hQr7 : (Q+zq)/10 = nq)
    (hWr7 : (W+zw)/10 = nw)
    (hVr7 : (V+zv)/10 = nv)
    (hUr7 : (U+zu)/10 = nu)
    (hPK7 : K = (P+1)%10+(15+np)%10)
    (hKJ7 : J = K%10+(K+zk)%10)
    (hJI7 : I = (J+1)%10+(J+zj)%10)
    (hIQ7 : Q = I%10+(I+zi)%10)
    (hQW7 : W = (Q+q/10)%10+(q+nq)%10)
    (hWV7 : V = (W+w/10)%10+(w+nw)%10)
    (hVU7 : U = (V+v/10)%10+(V+zv)%10) :
    np = 1 ∧ P = 18 := by
  have _retained_hPbound := hPbound
  have _retained_hKbound := hKbound
  have _retained_hJbound := hJbound
  have _retained_hIbound := hIbound
  have _retained_hQbound := hQbound
  have _retained_hWbound := hWbound
  have _retained_hVbound := hVbound
  have _retained_hUbound := hUbound
  have _retained_hzp := hzp
  have _retained_hzk := hzk
  have _retained_hzj := hzj
  have _retained_hzi := hzi
  have _retained_hzq := hzq
  have _retained_hzw := hzw
  have _retained_hzv := hzv
  have _retained_hzu := hzu
  have _retained_hPr7 := hPr7
  have _retained_hKr7 := hKr7
  have _retained_hJr7 := hJr7
  have _retained_hIr7 := hIr7
  have _retained_hQr7 := hQr7
  have _retained_hWr7 := hWr7
  have _retained_hVr7 := hVr7
  have _retained_hUr7 := hUr7
  have _retained_hPK7 := hPK7
  have _retained_hKJ7 := hKJ7
  have _retained_hJI7 := hJI7
  have _retained_hIQ7 := hIQ7
  have _retained_hQW7 := hQW7
  have _retained_hWV7 := hWV7
  have _retained_hVU7 := hVU7
  have hcases := sixth_fifteen_patterns j i q w v u nk nj ni nq nw nv nu
    hk hj hi hq hw hv hu hJ hI hQ hW hV hU hVr hUr
  rcases hcases with
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact False.elim
      (seventh_low_start_impossible P K J np zk zj hp hKr7 hJr7 hPK7 hKJ7)
  · rcases seventh_high_start_or_zero P K J I np zk zj
        hp hzk hzj hKr7 hJr7 hPK7 hKJ7 hJI7 with hKfifteen | hIzero
    · exact seventh_fifteen_head P np zp hPbound hp hzp hPr7
        (by simpa only [hKfifteen] using hPK7)
    · have hziSmall : zi<10 := Nat.lt_trans hzi (by decide)
      have hQeq : Q=zi := by
        simpa only [hIzero,Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt hziSmall]
          using hIQ7
      have hQsmall : Q≤1 := by
        rw [hQeq]
        exact Nat.le_of_lt_succ hzi
      exact False.elim
        (seventh_second_zero_impossible Q W V U nq nw zq zw zv zu
          hQsmall hzq hzw hzv hzu hQr7 hWr7
          (by simpa only [Nat.reduceDiv] using hQW7)
          (by simpa only [Nat.reduceDiv,Nat.add_zero] using hWV7)
          (by simpa only [Nat.reduceDiv] using hVU7) hUr7)
  · rcases seventh_high_start_or_zero P K J I np zk zj
        hp hzk hzj hKr7 hJr7 hPK7 hKJ7 hJI7 with hKfifteen | hIzero
    · exact seventh_fifteen_head P np zp hPbound hp hzp hPr7
        (by simpa only [hKfifteen] using hPK7)
    · have hdivZero : (I+zi)/10=0 := by
        rw [hIzero,Nat.zero_add]
        exact Nat.div_eq_of_lt (Nat.lt_trans hzi (by decide))
      exact False.elim (Nat.zero_ne_one (hdivZero.symm.trans hIr7))

#print axioms source_nine_fifteen_seventh_scalar

end Actual196SourceNineSeventhScalar
