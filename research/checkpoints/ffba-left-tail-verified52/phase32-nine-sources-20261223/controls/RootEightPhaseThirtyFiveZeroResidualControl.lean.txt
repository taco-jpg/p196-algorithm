import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback

/-! A concrete complete-word control for the upstream J0 residual.
It satisfies the phase34 and phase36 terminal equations and the required
reverse ports. Its phase39 forward outlet is0, so it is not a physical
returning trace. No freely selected carry is used. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelveSources PhaseThirtyFiveOnePullback
open PhaseEightSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFiveZeroResidualControl

abbrev A : List Nat := [12,16,16]
abbrev K : List Nat := [9,12,16,16]
abbrev M : List Nat := [6,14,14]
abbrev L : List Nat := [0,6,14,14]
abbrev N : List Nat := [6,11,10]
abbrev J : List Nat := [0,6,11,10]
abbrev U : List Nat := [10,0,13,3,2]
abbrev V : List Nat := [6,1,4,7,5]
abbrev R : List Nat := [12,2,8,14,10]
abbrev P : List Nat := [11,5,10,13,6,9]

private theorem all_control_bounds :
    bounded A ∧ bounded K ∧ bounded M ∧ bounded L ∧ bounded N ∧
      bounded J ∧ bounded U ∧ bounded V ∧ bounded R ∧ bounded P := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro x hx
    simp only [A,K,M,L,N,J,U,V,R,P,List.mem_cons,
      List.not_mem_nil,or_false] at hx
    omega

/-- The upstream residual is a true finite control, including both
source outlets1, target forward outlet1 and target reverse outlet0. -/
theorem zero_phase34_residual_control :
    bounded A ∧ bounded K ∧ bounded M ∧ bounded L ∧ bounded N ∧ bounded J ∧
      K=9::A ∧ L=0::M ∧ J=0::N ∧
      A≠[] ∧ N≠[] ∧ K.headD 0≤10 ∧
      M=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 ∧
      L=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 ∧
      exitCarry A 1=1 ∧ exitCarry A.reverse 1=1 ∧
      exitCarry K 1=1 ∧ exitCarry K.reverse 1=1 ∧
      phase34AfterCell 0 M=N++[10] ∧
      phase34AfterFive (0::L)=(5::J)++[10] ∧
      N.length=A.length ∧
      exitCarry N 0=1 ∧ exitCarry N.reverse 1=0 ∧
      exitCarry J 0=1 ∧ exitCarry J.reverse 1=0 := by
  have hb := all_control_bounds
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,
    hb.2.2.2.2.1,hb.2.2.2.2.2.1,?_⟩
  decide

/-- The same control also retains the complete later terminal4/8/16
equations and the actual c0/d0/p5 row. No global trace is asserted. -/
theorem zero_phase36_phase38_control :
    bounded U ∧ bounded V ∧ bounded R ∧ bounded P ∧
      U=N152CarrySeparation.NeutralRunInverse.aligned (5::J) 0 1 ∧
      phase36AfterFourteen U=V++[4] ∧
      V=6::1::[4,7,5] ∧ V.tail≠[] ∧
      exitCarry V 0=0 ∧ exitCarry V.reverse 0=0 ∧
      exitCarry V.tail.reverse 0=0 ∧
      exitCarry V.tail.tail.reverse 0=0 ∧
      R=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 ∧
      phase8Prefix R 8=P ∧
      phase8Prefix (R++[8]) 8=P++[16] ∧
      P.tail.headD 0=5 ∧
      exitCarry P.tail.reverse 1=0 ∧ exitCarry P.reverse 1=1 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 0 1).reverse 1=0 := by
  have hb := all_control_bounds
  refine ⟨hb.2.2.2.2.2.2.1,hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2.1,hb.2.2.2.2.2.2.2.2.2,?_⟩
  decide

/-- This exact local control fails the accepted physical Q39 forward
outlet1. It is not a returning-cycle witness. -/
theorem zero_control_forward_obstruction :
    exitCarry P 0=0 ∧ exitCarry P 0≠1 := by
  decide

#print axioms zero_phase34_residual_control
#print axioms zero_phase36_phase38_control
#print axioms zero_control_forward_obstruction
end PhaseThirtyFiveZeroResidualControl
end UniformCapLeftTailDynamics
