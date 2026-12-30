import P196.Agent104P620Witness.PrefixInverse

/-!
Sixth-column coupling for the retained C2 b-one growing history.
All incoming and following carry bits remain independent parameters until
the displayed SAME-column equations relate them. This scalar module
introduces no actual-orbit entrance or inverse-predecessor table.
-/
namespace Actual196C2BOneGrowingSixthScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_non_nine_balance
    (out a lo hi n : Nat) (hlo : lo<2) (hn : n<2)
    (hc : carry a n=hi)
    (he : out=lowDigit a lo+lowDigit a n) (hne : out≠9) :
    carry a lo=hi ∧ out+20*hi=2*a+lo+n := by
  have hlo01 : lo=0 ∨ lo=1 := by omega
  have hn01 : n=0 ∨ n=1 := by omega
  rcases hlo01 with rfl | rfl <;> rcases hn01 with rfl | rfl
  all_goals
    simp only [carry,lowDigit] at hc he ⊢
    constructor <;> omega

theorem bone_growing_sixth_scalar
    (j u sigma v R E B C nE nB nC : Nat)
    (hj : j<2) (hu : u<2) (hsigma : sigma<2) (hv : v<2)
    (hjsigma : j≤sigma)
    (hnE : nE<2) (hnB : nB<2) (hnC : nC<2)
    (hR : R+j=3+sigma+9*v)
    (hEc : carry E nE+j+u=1+2*j*u)
    (hBc : carry B nB+j+u=1+j*u)
    (hCc : carry C nC+j*u=j+u)
    (hER : R=lowDigit E 0+lowDigit E nE)
    (hBE : E=lowDigit B 1+lowDigit B nB)
    (hCB : B=lowDigit C 0+lowDigit C nC) :
    C+j*u=7+3*j+3*u+v ∧
      nC+j+u=1+2*j*u ∧ carry C 0+j*u=j+u := by
  have hRlo : 3≤R := by omega
  have hRhi : R≤13 := by omega
  have hRne : R≠9 := by omega
  have hEpos : 0<E := by
    by_cases hE0 : E=0
    · rw [hE0] at hER
      simp only [lowDigit] at hER
      omega
    · omega
  have hEne : E≠9 := by
    intro hE9
    rw [hE9] at hER
    have hnext : nE=0 ∨ nE=1 := by omega
    rcases hnext with rfl | rfl <;>
      simp only [lowDigit] at hER <;> omega
  have hBne : B≠9 := by
    intro hB9
    rw [hB9] at hBE
    have hnext : nB=0 ∨ nB=1 := by omega
    rcases hnext with rfl | rfl <;>
      simp only [lowDigit] at hBE <;> omega
  have hEbal := nongrowing_non_nine_balance
    R E 0 (carry E nE) nE (by decide) hnE rfl hER hRne
  have hBbal := nongrowing_non_nine_balance
    E B 1 (carry B nB) nB (by decide) hnB rfl hBE hEne
  have hCbal := nongrowing_non_nine_balance
    B C 0 (carry C nC) nC (by decide) hnC rfl hCB hBne
  have hj01 : j=0 ∨ j=1 := by omega
  have hu01 : u=0 ∨ u=1 := by omega
  have hv01 : v=0 ∨ v=1 := by omega
  rcases hj01 with rfl | rfl <;>
    rcases hu01 with rfl | rfl <;>
    rcases hv01 with rfl | rfl
  all_goals
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,
      Nat.add_zero,Nat.zero_add] at hEc hBc hCc hR ⊢
    constructor
    · omega
    · constructor <;> omega

#print axioms bone_growing_sixth_scalar

end Actual196C2BOneGrowingSixthScalar
