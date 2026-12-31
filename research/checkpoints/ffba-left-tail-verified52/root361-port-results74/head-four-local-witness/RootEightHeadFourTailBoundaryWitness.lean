import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A literal witness for the exact head-four right-tail premise set,
including its retained following phase60 equation and true carry outlets.
All three terminal16 witnesses are explicit. These local premises are
consistent; no returning cap or literal196 orbit occurrence is asserted.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace HeadFourTailBoundaryWitness

structure HeadFourTailConditions (T G J H : List Nat) : Prop where
  source_bounded : bounded T
  image_word : G=N152CarrySeparation.NeutralRunInverse.aligned T 0 1
  image_bounded : bounded G
  source_state : Terminal16State (T++[17]) 0
  source_reverse : exitCarry T.reverse 1=0
  source_forward : exitCarry T 0=1
  image_reverse : exitCarry G.reverse 0=1
  output_bounded : bounded J
  complete_map : paddedScan G 0 0 0 5=J
  output_reverse : exitCarry J.reverse 1=0
  output_forward : exitCarry J 1=0
  output_state : Terminal16State ((15::J)++[13]) 5
  following_image_bounded :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1)
  following_bounded : bounded H
  following_map :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 1 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 0) 7=H
  following_reverse : exitCarry H.reverse 1=0
  following_forward : exitCarry H 0=1
  following_state : Terminal16State (H++[15]) 2

theorem head_four_tail_local_witness :
    HeadFourTailConditions [5,6,10] [10,13,1] [0,5,5,6] [3,2,2,5,11] := by
  refine
    { source_bounded := ?_
      image_word := by decide
      image_bounded := ?_
      source_state := ?_
      source_reverse := by decide
      source_forward := by decide
      image_reverse := by decide
      output_bounded := ?_
      complete_map := by decide
      output_reverse := by decide
      output_forward := by decide
      output_state := ?_
      following_image_bounded := ?_
      following_bounded := ?_
      following_map := by decide
      following_reverse := by decide
      following_forward := by decide
      following_state := ?_ }
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · refine ⟨[5,1,9,8],0,0,?_,by decide,by decide,by decide⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · refine ⟨[9,10,13,1,5,8],0,6,?_,by decide,by decide,by decide⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · change bounded [1,10,10,13]
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · refine ⟨[1,10,10,13,7,8],1,1,?_,by decide,by decide,by decide⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega

#print axioms head_four_tail_local_witness
end HeadFourTailBoundaryWitness
end UniformCapLeftTailDynamics
