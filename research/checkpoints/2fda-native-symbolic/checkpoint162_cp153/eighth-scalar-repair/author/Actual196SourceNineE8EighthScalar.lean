import P196.Agent104P620Witness.PrefixInverse

/-!
Eighth-column consequences of the retained SAME seven-map chain.
This file proves only scalar implications. The actual-map attachment must
supply every displayed equation on its original witnesses.
No inverse enumeration or additional original entrance is used.
-/
namespace Actual196SourceNineE8EighthScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem small_terminal_frame_impossible
    (V U zv zu : Nat) (hVlo : 9≤V) (hVhi : V≤12)
    (hzv : zv<2) (hzu : zu<2)
    (hVr : (V+zv)/10=1)
    (hVU : U=(V+1)%10+(V+zv)%10)
    (hUr : (U+zu)/10=1) : False := by
  by_cases hV9 : V=9
  · have hzv1 : zv=1 := by omega
    rw [hV9,hzv1] at hVU
    have hU0 : U=0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hVU
    omega
  · have hV10 : 10≤V := by omega
    have hmod1 : (V+1)%10=V+1-10 := by omega
    have hmodz : (V+zv)%10=V+zv-10 := by omega
    rw [hmod1,hmodz] at hVU
    have hU6 : U≤6 := by omega
    omega

theorem seventh_first_reverse_zero
    (I Q W V U zk zj zi nq nw zq zw zv zu : Nat)
    (hzk : zk<2) (hzj : zj<2) (hzi : zi<2)
    (hzq : zq<2) (hzw : zw<2) (hzv : zv<2) (hzu : zu<2)
    (hI : I=1+2*zk+zj)
    (hQ : Q=2*I+zi)
    (hQr : (Q+zq)/10=nq)
    (hW : W=(Q+1)%10+3+nq)
    (hWr : (W+zw)/10=nw)
    (hV : V=W%10+8+nw)
    (hVr : (V+zv)/10=1)
    (hVU : U=(V+1)%10+(V+zv)%10)
    (hUr : (U+zu)/10=1) : zk=0 := by
  by_cases hzero : zk=0
  · exact hzero
  · have hone : zk=1 := by omega
    have hIlo : 3≤I := by omega
    have hIhi : I≤4 := by omega
    have hQlo : 6≤Q := by omega
    have hQhi : Q≤9 := by omega
    by_cases hQ9 : Q=9
    · have hnq : nq≤1 := by omega
      have hWlo : 3≤W := by omega
      have hWhi : W≤4 := by omega
      have hnw : nw=0 := by omega
      have hVlo : 11≤V := by omega
      have hVhi : V≤12 := by omega
      exact False.elim (small_terminal_frame_impossible
        V U zv zu (by omega) hVhi hzv hzu hVr hVU hUr)
    · have hQ8 : Q≤8 := by omega
      have hnq : nq=0 := by omega
      have hWlo : 10≤W := by omega
      have hWhi : W≤12 := by omega
      have hnw : nw=1 := by omega
      have hVlo : 9≤V := by omega
      have hVhi : V≤11 := by omega
      exact False.elim (small_terminal_frame_impossible
        V U zv zu hVlo (by omega) hzv hzu hVr hVU hUr)

theorem p_eighth_cases
    (P K sigma kappa : Nat)
    (hP : P≤9) (hsigma : sigma<2)
    (hKr : (K+kappa)/10=0)
    (hPK : K=(P+1)%10+(18+sigma)%10) :
    (P=0 ∧ sigma=0 ∧ K=9) ∨ (P=9 ∧ K=8+sigma) := by
  have hK9 : K≤9 := by omega
  have h18 : (18+sigma)%10=8+sigma := by omega
  rw [h18] at hPK
  by_cases hP9 : P=9
  · right
    refine ⟨hP9,?_⟩
    rw [hP9] at hPK
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hPK
  · have hP8 : P≤8 := by omega
    have hmod : (P+1)%10=P+1 := by omega
    rw [hmod] at hPK
    left
    exact ⟨by omega,by omega,by omega⟩

theorem b_eighth_cases
    (w B beta gamma A alpha P : Nat)
    (hw : w<2) (hbeta : beta<2)
    (hgamma : gamma<2) (halpha : alpha<2)
    (hB : B<19) (hA : A<19)
    (hprior : carry (9+9*w) beta=w)
    (hBr : carry B gamma=beta)
    (hBA : A=lowDigit B w+lowDigit (9+9*w) beta)
    (hAr : carry A alpha=1)
    (hAP : P=lowDigit A 0)
    (hPcases : P=0 ∨ P=9) :
    beta≤w ∧ carry B w=beta ∧
      ((A=10 ∧ P=0 ∧ B=1+9*beta) ∨
       (A=9 ∧ P=9 ∧ B=9*beta)) := by
  have hAcases : (A=10 ∧ P=0) ∨ (A=9 ∧ P=9) := by
    simp only [carry] at hAr
    simp only [lowDigit,Nat.add_zero] at hAP
    rcases hPcases with hP0 | hP9
    · left
      exact ⟨by omega,hP0⟩
    · right
      exact ⟨by omega,hP9⟩
  have hwcases : w=0 ∨ w=1 := by omega
  have hbetacases : beta=0 ∨ beta=1 := by omega
  have hgammacases : gamma=0 ∨ gamma=1 := by omega
  have hBvalue : B=A-9+9*beta := by
    rcases hAcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hwcases with rfl | rfl <;>
      rcases hbetacases with rfl | rfl <;>
      rcases hgammacases with rfl | rfl <;>
      simp only [carry,lowDigit,Nat.reduceMul,Nat.reduceAdd,
        Nat.reduceSub,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,
        Nat.zero_add] at hprior hBr hBA ⊢ <;>
      omega
  rw [hBvalue]
  rcases hAcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hwcases with rfl | rfl <;>
    rcases hbetacases with rfl | rfl <;>
    simp [carry] at hprior ⊢

#print axioms seventh_first_reverse_zero
#print axioms p_eighth_cases
#print axioms b_eighth_cases

end Actual196SourceNineE8EighthScalar
