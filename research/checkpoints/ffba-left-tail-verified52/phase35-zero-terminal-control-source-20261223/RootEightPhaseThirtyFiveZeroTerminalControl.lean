import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback

/-! A separate complete-word J0 control through the local phase37--40
terminal trace. The earlier phase32 and later phase40/42 maps are not
supplied, and no ReturningLeftCap witness is asserted. All displayed
ports are actual scans of the same literal words. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelveSources PhaseThirtyFiveOnePullback
open PhaseEightSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFiveZeroTerminalControl

abbrev A : List Nat := [12,11,16,16]
abbrev K : List Nat := [9,12,11,16,16]
abbrev M : List Nat := [6,4,14,14]
abbrev L : List Nat := [0,6,4,14,14]
abbrev N : List Nat := [6,10,9,10]
abbrev J : List Nat := [0,6,10,9,10]
abbrev U : List Nat := [10,0,13,1,0,2]
abbrev V : List Nat := [6,1,4,5,1,2]
abbrev R : List Nat := [12,2,8,10,2,4]
abbrev P : List Nat := [11,5,10,9,3,6,12]

def cutQ : Nat → List Nat
  | 33 => 12::9::K
  | 34 => 5::0::L
  | 35 => 7::5::J
  | 36 => 14::U
  | 37 => 8::V
  | 38 => R++[8]
  | 39 => P
  | 40 => N152CarrySeparation.NeutralRunInverse.aligned P 0 1
  | _ => []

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
      V=6::1::[4,5,1,2] ∧ V.tail≠[] ∧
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

/-- This longer control meets both actual Q39 outlets and the paired
phase37/39 terminal state. It remains only a local cut. -/
theorem zero_control_actual_ports :
    exitCarry P 0=1 ∧ exitCarry P.reverse 1=1 ∧
      exitCarry P.tail.reverse 1=0 ∧
      V.getLastD 0=2 ∧ exitCarry V.dropLast 0=0 ∧
      P.getLastD 0=12 ∧ exitCarry P.dropLast 0=0 := by
  decide

/-- The complete existing phase37--40 terminal predicate holds for this
finite local cut. No earlier or later ReturningLeftCap edge is assumed. -/
theorem zero_local_terminal_trace :
    PhaseThirtySevenFortyTerminalTrace cutQ := by
  have hb := all_control_bounds
  have hV : bounded V := hb.2.2.2.2.2.2.2.1
  have hR : bounded R := hb.2.2.2.2.2.2.2.2.1
  have hP : bounded P := hb.2.2.2.2.2.2.2.2.2
  have h40 : bounded (cutQ 40) := by
    change bounded [2,12,0,9,7,13,5]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  refine ⟨V,R,P,rfl,hV,?_,?_,?_,?_,hR,rfl,?_,hP,rfl,
    ?_,?_,rfl,h40,?_,?_,?_,?_,?_,?_⟩ <;> decide

#print axioms zero_phase34_residual_control
#print axioms zero_phase36_phase38_control
#print axioms zero_control_actual_ports
#print axioms zero_local_terminal_trace
end PhaseThirtyFiveZeroTerminalControl
end UniformCapLeftTailDynamics
