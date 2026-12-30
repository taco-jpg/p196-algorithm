import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoU9ExcessTwoFourFiveCut
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoU9EightTenCoupledCut
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoU9EightFifteenEightExclusion

/-! Join the original phase2 alternatives to the identical downstream maps.
All complete tails remain. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseTwoU9ExcessTwoFourFiveCut B581PhaseTwoU9EightTenCoupledCut
open B581U9PhaseFourOneTwoExclusion B581PhaseTwoU9EightFifteenEightExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseTwoCoupledSelection

def U9SelectedPhaseTwoCases (W D Z F : List Nat) : Prop :=
  ∃ x y H l s i, W=x::y::H ∧
    ((x=4 ∧ y=5 ∧ l=0 ∧ s=0 ∧ i=1) ∨
     (x=8 ∧ y=10 ∧ l=1 ∧ s=1 ∧ i=0 ∧
       ((H.headD 0=11 ∧ D.headD 0=5 ∧ Z.headD 0=10 ∧ F.headD 0=10) ∨
        (H.headD 0=12 ∧ D.headD 0=6 ∧ Z.headD 0=12 ∧ F.headD 0=15))) ∨
     (x=8 ∧ y=15 ∧ l=1 ∧ s=0 ∧ i=1 ∧
       (D.headD 0=0 ∨ D.headD 0=6 ∨ D.headD 0=7))) ∧
    exitCarry H l=0 ∧ Terminal16State (H++[10]) (y-x) ∧
    AlignedPaddedState H (D++[16]) l 0 0 1 8 s ∧
    paddedScan (aligned H l 0) i 0
      (1-i+exitCarry (aligned H l 0).reverse 0) 8=D++[16]

theorem phase2_u9_complete_case_selection
    (W D Z F E : List Nat)
    (hCases : PhaseTwoU9DoubleNineCases W D)
    (hDState : Terminal16State D 1)
    (hDMap : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0)
    (hDExact : paddedScan (aligned D 0 1) 1 1
      (8+exitCarry (aligned D 0 1).reverse 1) 4=Z++[10])
    (hZState : Terminal16State (Z++[10,13]) 9)
    (hZMap : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hZExact : paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hFState : Terminal16State (F++[10]) 9)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hFExact : paddedScan (aligned F 1 0) 0 0
      (3+exitCarry (aligned F 1 0).reverse 0) 8=5::(E++[16]))
    (hEState : Terminal16State (E++[16,16]) 2) :
    ¬(D.headD 0=1 ∨ D.headD 0=2) ∧ U9SelectedPhaseTwoCases W D Z F := by
  refine ⟨?_,?_⟩
  · intro hSmall
    exact phase4_phase6_phase8_u9_one_two_impossible D Z F E
      hDState hDMap hDExact hZMap hZExact hFMap hEState hSmall
  · obtain ⟨x,y,H,l,s,i,hWWord,hRows,hForward,hState,hMap,hExact⟩ := hCases
    rcases hRows with ⟨rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨4,5,H,0,0,1,hWWord,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,
        hForward,hState,hMap,hExact⟩
    · have hHeads := phase2_u9_eight_ten_coupled_head_cases H D Z F E
        hState hMap hExact hDState hDMap hDExact
        hZState hZMap hZExact hFState hFMap hFExact hEState
      exact ⟨8,10,H,1,1,0,hWWord,
        Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,hHeads⟩),
        hForward,hState,hMap,hExact⟩
    · have hHeads := phase2_u9_eight_fifteen_head_zero_six_seven H D Z F E
        hState hMap
        (by simpa only [Nat.reduceSub,Nat.zero_add] using hExact)
        hDState hDMap hDExact hZMap hZExact hFMap hEState
      exact ⟨8,15,H,1,0,1,hWWord,
        Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl,hHeads⟩),
        hForward,hState,hMap,hExact⟩

#print axioms phase2_u9_complete_case_selection
end B581U9PhaseTwoCoupledSelection
end UniformCapLeftTailDynamics
