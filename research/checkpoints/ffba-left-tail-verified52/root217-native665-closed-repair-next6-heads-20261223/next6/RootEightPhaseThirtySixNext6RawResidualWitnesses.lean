import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixFollowingSources

/-! Exact finite models only of the raw next6 residual, not ReturningLeftCap
or the full actual trace. Earlier phase32/34 constraints remain necessary.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtySixNext6RawResidualWitnesses

theorem three_case_raw_residual :
    bounded ([0,15] : List Nat) ∧ bounded ([1,11] : List Nat) ∧
    bounded ([7,3] : List Nat) ∧
    exitCarry [0,15] 0=1 ∧ exitCarry ([0,15] : List Nat).reverse 1=0 ∧
    aligned [0,15] 0 1=[1,11] ∧
    exitCarry ([7,3] : List Nat).reverse 0=0 ∧ exitCarry [7,3] 1=0 ∧
    ([7,3] : List Nat)++[4]=
      phase36Scan [1,11] ((6+1)/10) ((6+exitCarry ([1,11] : List Nat).reverse 0)%10) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  all_goals rfl

theorem seven_case_raw_residual :
    bounded ([15] : List Nat) ∧ bounded ([11] : List Nat) ∧
    bounded ([8] : List Nat) ∧
    exitCarry [15] 0=1 ∧ exitCarry ([15] : List Nat).reverse 1=1 ∧
    aligned [15] 0 1=[11] ∧
    exitCarry ([8] : List Nat).reverse 0=0 ∧ exitCarry [8] 1=0 ∧
    ([8] : List Nat)++[4]=
      phase36Scan [11] ((15+1)/10) ((15+exitCarry ([11] : List Nat).reverse 0)%10) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have h : x=15 := List.mem_singleton.mp hx
    subst x
    decide
  · intro x hx
    have h : x=11 := List.mem_singleton.mp hx
    subst x
    decide
  · intro x hx
    have h : x=8 := List.mem_singleton.mp hx
    subst x
    decide
  all_goals rfl

#print axioms three_case_raw_residual
#print axioms seven_case_raw_residual

end PhaseThirtySixNext6RawResidualWitnesses
end UniformCapLeftTailDynamics
