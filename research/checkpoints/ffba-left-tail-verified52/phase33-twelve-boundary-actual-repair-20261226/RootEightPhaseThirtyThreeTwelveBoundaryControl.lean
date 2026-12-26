import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseEightSixteenPrefix

/-! A complete local phase34/36 boundary control. The actual full words
satisfy the following-reverse-zero outlet at phase37. This is not a
returning cycle or a complete phase31/41--45 trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelveSources PhaseThirtyTwoPrefix PhaseEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTwelveBoundaryControl

def T : List Nat := [9,10,8,4,12]
def D : List Nat := [5,0,1,17,9,5]
def E : List Nat := [7,5,1,9,7,15]
def U : List Nat := [14,10,2,18,15,11]
def Z : List Nat := [8,6,3,11,15,8]

/-- K=[10,8,4,12], L=[1,17,9,5], J=[1,9,7,15], V=[6,3,11,15,8]
satisfy every local source hypothesis and the extra outlet on S=V.tail.
The independent earlier and later complete traces are not asserted. -/
theorem complete_phase34_thirty_six_boundary_control :
    bounded T ∧ bounded D ∧ bounded E ∧ bounded U ∧ bounded Z ∧
    exitCarry T.reverse 1=1 ∧ exitCarry T 1=1 ∧
    D=aligned (12::T) 0 1 ∧
    phase34Prefix D=E++[10] ∧
    E.headD 0=7 ∧ exitCarry E.tail.reverse 1=0 ∧ exitCarry E 0=1 ∧
    U=aligned E 0 1 ∧ phase18Prefix U=Z++[4] ∧
    Z.headD 0=8 ∧ exitCarry Z.tail.reverse 0=0 ∧
    TwelveSuffixSources T D E U Z ∧
    exitCarry Z.tail.tail.reverse 0=0 := by
  have hT : bounded T := by
    intro x hx
    simp only [T,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx | hx | hx <;> omega
  have hD : bounded D := by
    intro x hx
    simp only [D,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> omega
  have hE : bounded E := by
    intro x hx
    simp only [E,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> omega
  have hU : bounded U := by
    intro x hx
    simp only [U,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> omega
  have hZ : bounded Z := by
    intro x hx
    simp only [Z,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
    rcases hx with hx | hx | hx | hx | hx | hx <;> omega
  have hsource := phase34_thirty_six_twelve_sources T D E U Z hT hD hE hU hZ
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨hT,hD,hE,hU,hZ,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hsource,rfl⟩

/-- The genuine next complete map rejects this control under the full
late s=5 correlation. The weaker S.reverse-zero outlet alone did not. -/
theorem phase38_boundary_control_rejected :
    aligned Z.tail 0 0=[12,7,3,11,17] ∧
    PhaseEightSixteenPrefix.phase8Prefix (aligned Z.tail 0 0) 8=
      [11,10,10,5,10,16] ∧
    exitCarry
      (PhaseEightSixteenPrefix.phase8Prefix (aligned Z.tail 0 0) 8).tail.reverse 1=1 ∧
    exitCarry
      (PhaseEightSixteenPrefix.phase8Prefix (aligned Z.tail 0 0) 8).tail.reverse 1≠0 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  decide

#print axioms complete_phase34_thirty_six_boundary_control
#print axioms phase38_boundary_control_rejected
end PhaseThirtyThreeTwelveBoundaryControl
end UniformCapLeftTailDynamics
