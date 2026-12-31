import P196.Agent104P620Witness.PrefixInverse

/-!
Ninth-column consequences of the retained first head18 port case.
The five permitted target values include the emitted-nine alternative.
Only the displayed SAME scalar equations are used.
-/
namespace Actual196HeadEighteenFirstCaseNinthScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem first_case_positive_ninth_bounds
    (A Q J I k m n : Nat) (hm : m<2)
    (hA : carry A n=0)
    (hQ : Q=lowDigit A 1+9)
    (hJ : J=lowDigit Q 0+5)
    (hI : I=lowDigit J 1+k)
    (hK : carry J m=k)
    (hvalues : I=1 ∨ I=2 ∨ I=3 ∨ I=4 ∨ I=9) :
    3≤A ∧ A≤7 ∧ Q=A+10 ∧ J=A+5 ∧
    ((A=3 ∧ k=0 ∧ I=9) ∨
     (A=4 ∧ k=1 ∧ I=1) ∨
     (5≤A ∧ A≤7 ∧ k=1 ∧ I+3=A)) := by
  have hA9 : A≤9 := by
    change (A+n)/10=0 at hA
    omega
  by_cases hNine : A=9
  · subst A
    have hQ9 : Q=9 := by
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hQ
    subst Q
    have hJ14 : J=14 := by
      simpa only [lowDigit,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using hJ
    subst J
    have hk1 : k=1 := by
      change (14+m)/10=k at hK
      omega
    have hI6 : I=6 := by
      simpa only [hk1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hI
    rcases hvalues with h | h | h | h | h <;> omega
  · have hA8 : A≤8 := by omega
    have hmodA : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    change Q=(A+1)%10+9 at hQ
    rw [hmodA] at hQ
    have hQA : Q=A+10 := by omega
    have hmodQ : Q%10=A := by omega
    change J=Q%10+5 at hJ
    rw [hmodQ] at hJ
    change I=(J+1)%10+k at hI
    change (J+m)/10=k at hK
    have hbounds : 3≤A ∧ A≤7 := by
      rcases hvalues with h | h | h | h | h <;> omega
    have hcases : (A=3 ∧ k=0 ∧ I=9) ∨
        (A=4 ∧ k=1 ∧ I=1) ∨
        (5≤A ∧ A≤7 ∧ k=1 ∧ I+3=A) := by
      by_cases hThree : A=3
      · exact Or.inl ⟨hThree,by omega,by omega⟩
      · by_cases hFour : A=4
        · have hk1 : k=1 := by
            rcases hvalues with h | h | h | h | h <;> omega
          exact Or.inr (Or.inl ⟨hFour,hk1,by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega,hbounds.2,by omega,by omega⟩)
    exact ⟨hbounds.1,hbounds.2,hQA,hJ,hcases⟩

#print axioms first_case_positive_ninth_bounds

end Actual196HeadEighteenFirstCaseNinthScalar
