import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A literal witness for the isolated B-row phase32/34/36 boundary.
No phase28/30 history, ReturningLeftCap, or original 196 orbit is asserted.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadTenBLocalWitness

def LocalConditions (W V P Z : List Nat) : Prop :=
  bounded W ∧ bounded V ∧ bounded P ∧ bounded Z ∧
  bounded (aligned W 0 0) ∧ bounded (aligned V 1 1) ∧
  bounded (aligned P 1 1) ∧
  W=11::16::W.drop 2 ∧ V=7::7::V.drop 2 ∧
  P=11::11::P.drop 2 ∧ Z=10::8::Z.drop 2 ∧
  exitCarry (W.drop 2).reverse 0=0 ∧
  exitCarry (V.drop 2).reverse 1=0 ∧
  exitCarry (P.drop 2).reverse 1=1 ∧
  Terminal16State (W++[10]) 3 ∧
  Terminal16State (V++[16,16]) 4 ∧
  Terminal16State (P++[10,13]) 5 ∧
  Terminal16State (Z++[4,10]) 6 ∧
  paddedScan (aligned W 0 0) 1 0
    (3+exitCarry (aligned W 0 0).reverse 0) 8=V++[16] ∧
  paddedScan (aligned V 1 1) 0 1
    (5+exitCarry (aligned V 1 1).reverse 1) 4=P++[10] ∧
  paddedScan (aligned P 1 1) 0 0
    (5+exitCarry P.reverse 1+exitCarry (aligned P 1 1).reverse 0) 2=Z++[4]

theorem complete_local_b_row_witness :
    LocalConditions
      [11,16,9,1,2,4,4]
      [7,7,3,13,7,12,16]
      [11,11,12,13,13,12,10]
      [10,8,10,14,16,14,8] := by
  refine ⟨by simp [bounded],by simp [bounded],by simp [bounded],
    by simp [bounded],?_,?_,?_,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_,?_,?_,?_,
    by decide,by decide,by decide⟩
  · change bounded [3,13,9,3,4,8,8]
    simp [bounded]
  · change bounded [15,14,7,6,16,5,14]
    simp [bounded]
  · change bounded [4,4,6,8,8,6,2]
    simp [bounded]
  · refine ⟨[8,8,1,0,2,2,2,8],0,3,by simp [bounded],
      by decide,by decide,by decide⟩
  · refine ⟨[3,13,9,3,4,8,8,8,8],0,4,by simp [bounded],
      by decide,by decide,by decide⟩
  · refine ⟨[6,5,7,6,7,5,5,5,8],0,5,by simp [bounded],
      by decide,by decide,by decide⟩
  · refine ⟨[4,4,6,8,8,6,2,2,8],0,6,by simp [bounded],
      by decide,by decide,by decide⟩

end B581DHeadTenBLocalWitness
#print axioms B581DHeadTenBLocalWitness.complete_local_b_row_witness
end UniformCapLeftTailDynamics
