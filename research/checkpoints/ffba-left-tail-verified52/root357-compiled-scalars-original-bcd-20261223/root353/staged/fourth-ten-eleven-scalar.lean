import Std

/-! Correlated scalar cases for the fourth10/11 continuation.
All five carry bits are independently bounded. The final11/12 alternative
is an explicit input; no original-orbit or global row assertion is made.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics.B581U9SevenFourthTenElevenCarryScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem fourth_ten_eleven_positive_tail_cases
    (g a b d r t m w n j k z : Nat)
    (hA : a≤1) (hB : b≤1) (hD : d≤1)
    (hR : r≤1) (hT : t≤1)
    (hG : g=10 ∨ g=11)
    (hGCarry : (g+a)/10=1)
    (hM : m=g%10+(g+a)%10)
    (hW : w=(m+1)%10+9)
    (hWCarry : (w+b)/10=1)
    (hN : n=w%10+(w+b)%10)
    (hJ : j=(n+1)%10+1+(n+d)/10)
    (hJCarry : (j+r)/10=0)
    (hK : k=(j+1)%10+(j+r)%10)
    (hZ : z=k%10+3+(k+t)/10)
    (hTarget : z=11 ∨ z=12) :
    (g=10 ∧
      ((a=0 ∧ b=1 ∧ r=1 ∧ z=11) ∨
       (a=1 ∧ b=0 ∧ r=0 ∧ t=0 ∧ z=12))) ∨
    (g=11 ∧ a=1 ∧
      ((b=0 ∧ r=0 ∧ z=11) ∨
       (b=0 ∧ r=1 ∧ z=12) ∨
       (b=1 ∧ r=0 ∧ t=0 ∧ z=12))) := by
  have hACases : a=0 ∨ a=1 := by omega
  have hBCases : b=0 ∨ b=1 := by omega
  have hDCases : d=0 ∨ d=1 := by omega
  have hRCases : r=0 ∨ r=1 := by omega
  have hTCases : t=0 ∨ t=1 := by omega
  rcases hG with rfl | rfl
  all_goals rcases hACases with rfl | rfl
  all_goals rcases hBCases with rfl | rfl
  all_goals rcases hDCases with rfl | rfl
  all_goals rcases hRCases with rfl | rfl
  all_goals rcases hTCases with rfl | rfl
  all_goals subst m
  all_goals subst w
  all_goals subst n
  all_goals subst j
  all_goals subst k
  all_goals subst z
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hGCarry hWCarry hJCarry hTarget ⊢
  all_goals omega

#print axioms fourth_ten_eleven_positive_tail_cases
end UniformCapLeftTailDynamics.B581U9SevenFourthTenElevenCarryScalar
