import P196.Actual196OneGrowthFirstHitWord
import P196.Agent104P620Witness.PrefixInverse

/-!
Two scalar consequences for the original emitted-nine continuation.
The first consumes the SAME ordinary growing-word window, with both
source-nine boundary cases retained. The second translates that exact
fifth restriction to the four original sixth-column carry bits.
No actual entrance or whole-branch contradiction is asserted here.
-/
namespace Actual196C2BZeroEmittedWindowScalar

open SevenColumn Actual196OneGrowthFirstHitWord

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def EmittedWordFifthCases (A alpha beta eta P3 P4 : Nat) : Prop :=
  (alpha=0 ∧ A=9 ∧
    ((beta=0 ∧ eta=1 ∧ P3=10 ∧ P4=9) ∨
     (beta=1 ∧ eta=0 ∧ P3=11 ∧ P4=0))) ∨
  (alpha=1 ∧ beta=0 ∧ eta=0 ∧ P3=11 ∧ P4=2 ∧
    (A=9 ∨ A=10 ∨ A=11 ∨ A=14))

theorem emitted_word_fifth_cases
    (A aNext alpha F4 F5 fNext beta E3 E4 E5 eNext eta
      P3 P4 pNext xi X3 X4 : Nat)
    (hAlo : 9≤A) (hAhi : A≤18)
    (haNext : aNext<2) (hfNext : fNext<2)
    (heNext : eNext<2) (hpNext : pNext<2)
    (halpha : alpha<2) (hbeta : beta<2) (heta : eta<2)
    (hAc : carry A aNext=alpha)
    (hF4 : F4=9+alpha)
    (hF5 : F5=lowDigit A 1+lowDigit A aNext)
    (hFc : carry F5 fNext=beta)
    (hE3 : E3=4+carry F4 beta)
    (hE4 : E4=lowDigit F4 1+lowDigit F4 beta)
    (hE5 : E5=lowDigit F5 (carry F4 1)+lowDigit F5 fNext)
    (hEc : carry E5 eNext=eta)
    (hP3 : P3=lowDigit E3 1+lowDigit E3 (carry E4 eta))
    (hP4 : P4=lowDigit E4 0+lowDigit E4 eta)
    (hXi : carry P4 pNext=xi)
    (hX3 : X3=lowDigit P3 0+lowDigit 3 (carry P3 xi))
    (hX4 : X4=lowDigit P4 (carry P3 0)+lowDigit P3 xi)
    (hword : X3≠9 → X4≠9 → digitWeight X3+digitWeight X4≤9) :
    EmittedWordFifthCases A alpha beta eta P3 P4 := by
  have hacases : alpha=0 ∨ alpha=1 := by omega
  rcases hacases with ha0 | ha1
  · have hA9 : A=9 := by
      simp only [ha0,carry] at hAc
      omega
    have han0 : aNext=0 := by
      simp only [ha0,carry] at hAc
      omega
    have hF49 : F4=9 := by omega
    have hF59 : F5=9 := by
      simpa only [hA9,han0,lowDigit] using hF5
    have hbcases : beta=0 ∨ beta=1 := by omega
    left
    refine ⟨ha0,hA9,?_⟩
    rcases hbcases with hb0 | hb1
    · have hE49 : E4=9 := by
        simpa only [hF49,hb0,lowDigit] using hE4
      have hE34 : E3=4 := by
        simpa only [hF49,hb0,carry] using hE3
      have he1 : eta=1 := by
        by_cases h : eta=1
        · exact h
        have he0 : eta=0 := by omega
        have hP39 : P3=9 := by
          simpa only [hE34,hE49,he0,carry,lowDigit] using hP3
        have hP418 : P4=18 := by
          simpa only [hE49,he0,lowDigit] using hP4
        have hxi1 : xi=1 := by
          simp only [hP418,carry] at hXi
          omega
        have hX313 : X3=13 := by
          simpa only [hP39,hxi1,carry,lowDigit] using hX3
        have hX48 : X4=8 := by
          simpa only [hP418,hP39,hxi1,carry,lowDigit] using hX4
        have bad := hword (by omega) (by omega)
        simp only [hX313,hX48,digitWeight] at bad
        omega
      have hP310 : P3=10 := by
        simpa only [hE34,hE49,he1,carry,lowDigit] using hP3
      have hP49 : P4=9 := by
        simpa only [hE49,he1,lowDigit] using hP4
      exact Or.inl ⟨hb0,he1,hP310,hP49⟩
    · have hfn1 : fNext=1 := by
        simp only [hF59,hb1,carry] at hFc
        omega
      have hE40 : E4=0 := by
        simpa only [hF49,hb1,lowDigit] using hE4
      have hE50 : E5=0 := by
        simpa only [hF59,hF49,hfn1,carry,lowDigit] using hE5
      have he0 : eta=0 := by
        simp only [hE50,carry] at hEc
        omega
      have hE35 : E3=5 := by
        simpa only [hF49,hb1,carry] using hE3
      have hP311 : P3=11 := by
        simpa only [hE35,hE40,he0,carry,lowDigit] using hP3
      have hP40 : P4=0 := by
        simpa only [hE40,he0,lowDigit] using hP4
      exact Or.inr ⟨hb1,he0,hP311,hP40⟩
  · have hF410 : F4=10 := by omega
    have hE4eq : E4=1+beta := by
      simp only [hF410,lowDigit] at hE4
      omega
    have hE4small : E4≤2 := by omega
    have hE35 : E3=5 := by
      simp only [hF410,carry] at hE3
      omega
    have hEback : carry E4 eta=0 := by
      simp only [carry]
      omega
    have hP311 : P3=11 := by
      simpa only [hE35,hEback,lowDigit] using hP3
    have hP4eq : P4=2+2*beta+eta := by
      simp only [lowDigit] at hP4
      omega
    have hP4small : P4≤5 := by omega
    have hxi0 : xi=0 := by
      simp only [carry] at hXi
      omega
    have hX35 : X3=5 := by
      simpa only [hP311,hxi0,carry,lowDigit] using hX3
    have hX4eq : X4=4+2*beta+eta := by
      simp only [hP311,hxi0,carry,lowDigit] at hX4
      omega
    have hX4small : X4≤7 := by omega
    have hwindow := hword (by omega) (by omega)
    have hb0 : beta=0 := by
      simp only [hX35,digitWeight] at hwindow
      omega
    have he0 : eta=0 := by
      simp only [hX35,digitWeight] at hwindow
      omega
    have hP42 : P4=2 := by omega
    have hAcases : A=9 ∨ A=10 ∨ A=11 ∨ A=14 := by
      rw [hF410] at hE5
      change E5=lowDigit F5 1+lowDigit F5 fNext at hE5
      have hAbounded :
          A=9 ∨ A=10 ∨ A=11 ∨ A=12 ∨ A=13 ∨
          A=14 ∨ A=15 ∨ A=16 ∨ A=17 ∨ A=18 := by omega
      have hanCases : aNext=0 ∨ aNext=1 := by omega
      have hfnCases : fNext=0 ∨ fNext=1 := by omega
      rcases hAbounded with rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      all_goals
        rcases hanCases with rfl | rfl <;>
          rcases hfnCases with rfl | rfl
      all_goals
        subst F5
        subst E5
        simp only [ha1,hb0,he0,carry,lowDigit] at hAc hFc hEc <;> omega
    exact Or.inr ⟨ha1,hb0,he0,hP311,hP42,hAcases⟩

def EmittedOuterPortCases (delta epsilon kappa lam : Nat) : Prop :=
  (delta=0 ∧ epsilon=1 ∧ kappa=0 ∧ lam=1) ∨
  (delta=1 ∧ epsilon=0 ∧
    ((kappa=0 ∧ lam=1) ∨ (kappa=1 ∧ (lam=0 ∨ lam=1)))) ∨
  (delta=1 ∧ epsilon=1 ∧ kappa=1 ∧ lam=0)

theorem emitted_outer_port_cases
    (delta epsilon kappa lam H rho xi A alpha beta eta P3 P4 : Nat)
    (hd : delta<2) (he : epsilon<2) (hk : kappa<2) (hl : lam<2)
    (hrho : rho<2) (hports : delta=1 ∨ epsilon=1)
    (hH : H=8*delta+4*epsilon+2*kappa+1+lam)
    (hback : carry H rho=xi)
    (hA : A=H%10+8+xi)
    (hword : EmittedWordFifthCases A alpha beta eta P3 P4) :
    EmittedOuterPortCases delta epsilon kappa lam := by
  have hAcases : A=9 ∨ A=10 ∨ A=11 ∨ A=14 := by
    rcases hword with ⟨_ha0,hA9,_⟩ | ⟨_ha1,_hb0,_he0,_hP3,_hP4,hcases⟩
    · exact Or.inl hA9
    · exact hcases
  have hdCases : delta=0 ∨ delta=1 := by omega
  have heCases : epsilon=0 ∨ epsilon=1 := by omega
  have hkCases : kappa=0 ∨ kappa=1 := by omega
  have hlCases : lam=0 ∨ lam=1 := by omega
  rcases hdCases with rfl | rfl <;>
    rcases heCases with rfl | rfl <;>
    rcases hkCases with rfl | rfl <;>
    rcases hlCases with rfl | rfl
  all_goals
    subst H
    simp only [carry] at hback
    unfold EmittedOuterPortCases
    omega

#print axioms emitted_word_fifth_cases
#print axioms emitted_outer_port_cases

end Actual196C2BZeroEmittedWindowScalar
