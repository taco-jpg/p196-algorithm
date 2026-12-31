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
  have hACases : A=0 ∨ A=1 ∨ A=2 ∨ A=3 ∨ A=4 ∨
      A=5 ∨ A=6 ∨ A=7 ∨ A=8 ∨ A=9 := by omega
  have hmCases : m=0 ∨ m=1 := by omega
  rcases hACases with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    rcases hmCases with rfl | rfl <;>
    simp_all [lowDigit,carry] <;> omega

#print axioms first_case_positive_ninth_bounds

end Actual196HeadEighteenFirstCaseNinthScalar
