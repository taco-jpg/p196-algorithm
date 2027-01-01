import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! A finite boundary for the retained original phase44/46/48 maps.
The displayed tuple has all listed original ports and seven explicit literal
terminal-state witnesses, while the canonical phase49 remainder starts with8.
No phase42 map, complete ReturningLeftCap, or actual D504 instance is asserted.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyFourFortyEightHeadEightJointWitness

structure EarlierHeadEightData
    (Q43 Q44 Q45 Q46 Q47 Q48 Q49 V : List Nat) : Prop where
  bounded43 : bounded Q43
  bounded44 : bounded Q44
  bounded45 : bounded Q45
  bounded46 : bounded Q46
  bounded47 : bounded Q47
  bounded48 : bounded Q48
  bounded49 : bounded Q49
  boundedV : bounded V
  image44 : Q44=aligned Q43 0 0
  image46 : Q46=aligned Q45.tail 0 1++[13+exitCarry Q45.tail 0]
  image48 : Q48=aligned Q47 1 1
  map44 : paddedScan Q44 1 0 (4+exitCarry Q44.reverse 0) 8=Q45++[16]
  map46 : paddedScan Q46 1 1 (6+exitCarry Q46.reverse 1) 4=Q47++[10]
  map48 : paddedScan Q48 1 0 (1+exitCarry Q48.reverse 0) 2=Q49++[4]
  forward43 : exitCarry Q43 0=0
  reverse43 : exitCarry Q43.reverse 0=0
  reverse45 : exitCarry Q45.reverse 1=0
  reverse45tail : exitCarry Q45.tail.reverse 1=0
  forward47 : exitCarry Q47 1=1
  reverse47 : exitCarry Q47.reverse 1=1
  forward49 : exitCarry Q49 1=0
  reverse49 : exitCarry Q49.reverse 0=0
  forwardV : exitCarry V 0=0
  reverseV : exitCarry V.reverse 0=0
  state43 : Terminal16State (Q43++[4,10]) 5
  state45 : Terminal16State (Q45++[16,16]) 5
  state47 : Terminal16State (Q47++[10,13]) 7
  state49 : Terminal16State (Q49++[4,10]) 2
  stateV : Terminal16State (V++[4,10]) 3
  state45Tail : Terminal16State (Q45.drop 3++[16,16]) 10
  state47Tail : Terminal16State (Q47.drop 4++[10,13]) 1
  word45 : Q45=8::9::5::Q45.drop 3
  word47 : Q47=16::11::4::3::Q47.drop 4
  word49 : Q49=7::8::12::15::8::5::V
  reverse45Tail : exitCarry (Q45.drop 3).reverse 1=1
  reverse47Tail : exitCarry (Q47.drop 4).reverse 1=0
  forward47Tail : exitCarry (Q47.drop 4) 0=1

theorem earlier_head_eight_example :
    EarlierHeadEightData [6,7,9,12,16,10,3,0,2,4]
      [12,15,9,5,14,1,7,0,4,8] [8,9,5,15,10,6,8,7,4,12]
      [18,11,11,1,13,16,14,9,5,14] [16,11,4,3,5,11,12,4,15,10]
      [14,3,9,6,11,3,5,10,11,2] [7,8,12,15,8,5,8,6,3,4] [8,6,3,4] := by
  have hQ43 : bounded [6,7,9,12,16,10,3,0,2,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hQ44 : bounded [12,15,9,5,14,1,7,0,4,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hQ45 : bounded [8,9,5,15,10,6,8,7,4,12] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hQ46 : bounded [18,11,11,1,13,16,14,9,5,14] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hQ47 : bounded [16,11,4,3,5,11,12,4,15,10] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hQ48 : bounded [14,3,9,6,11,3,5,10,11,2] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hQ49 : bounded [7,8,12,15,8,5,8,6,3,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hV : bounded [8,6,3,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide
  have hFstate43 : bounded [10,15,12,18,16,12,9,9,11,11,11,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hstate43 : Terminal16State [6,7,9,12,16,10,3,0,2,4,4,10] 5 := by
    exact ⟨[10,15,12,18,16,12,9,9,11,11,11,8],1,5,hFstate43,by decide,by decide,by decide⟩
  have hFstate45 : bounded [12,15,9,5,14,10,16,9,13,17,17,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hstate45 : Terminal16State [8,9,5,15,10,6,8,7,4,12,16,16] 5 := by
    exact ⟨[12,15,9,5,14,10,16,9,13,17,17,8],1,5,hFstate45,by decide,by decide,by decide⟩
  have hFstate47 : bounded [18,11,11,10,13,16,14,9,5,14,14,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hstate47 : Terminal16State [16,11,4,3,5,11,12,4,15,10,10,13] 7 := by
    exact ⟨[18,11,11,10,13,16,14,9,5,14,14,8],1,7,hFstate47,by decide,by decide,by decide⟩
  have hFstate49 : bounded [14,12,18,15,11,12,14,10,11,11,11,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hstate49 : Terminal16State [7,8,12,15,8,5,8,6,3,4,4,10] 2 := by
    exact ⟨[14,12,18,15,11,12,14,10,11,11,11,8],1,2,hFstate49,by decide,by decide,by decide⟩
  have hFstateV : bounded [14,10,11,11,11,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hstateV : Terminal16State [8,6,3,4,4,10] 3 := by
    exact ⟨[14,10,11,11,11,8],1,3,hFstateV,by decide,by decide,by decide⟩
  have hFstate45Tail : bounded [14,14,10,16,9,13,17,17,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hstate45Tail : Terminal16State [15,10,6,8,7,4,12,16,16] 10 := by
    exact ⟨[14,14,10,16,9,13,17,17,8],1,10,hFstate45Tail,by decide,by decide,by decide⟩
  have hFstate47Tail : bounded [13,16,14,9,5,14,14,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hstate47Tail : Terminal16State [5,11,12,4,15,10,10,13] 1 := by
    exact ⟨[13,16,14,9,5,14,14,8],1,1,hFstate47Tail,by decide,by decide,by decide⟩
  exact {
    bounded43 := hQ43
    bounded44 := hQ44
    bounded45 := hQ45
    bounded46 := hQ46
    bounded47 := hQ47
    bounded48 := hQ48
    bounded49 := hQ49
    boundedV := hV
    image44 := by decide
    image46 := by decide
    image48 := by decide
    map44 := by decide
    map46 := by decide
    map48 := by decide
    forward43 := by decide
    reverse43 := by decide
    reverse45 := by decide
    reverse45tail := by decide
    forward47 := by decide
    reverse47 := by decide
    forward49 := by decide
    reverse49 := by decide
    forwardV := by decide
    reverseV := by decide
    state43 := hstate43
    state45 := hstate45
    state47 := hstate47
    state49 := hstate49
    stateV := hstateV
    state45Tail := hstate45Tail
    state47Tail := hstate47Tail
    word45 := by decide
    word47 := by decide
    word49 := by decide
    reverse45Tail := by decide
    reverse47Tail := by decide
    forward47Tail := by decide
  }

theorem earlier_map_head_eight_realizable :
    ∃ Q43 Q44 Q45 Q46 Q47 Q48 Q49 V : List Nat,
      EarlierHeadEightData Q43 Q44 Q45 Q46 Q47 Q48 Q49 V ∧ V.headD 0=8 := by
  exact ⟨[6,7,9,12,16,10,3,0,2,4],[12,15,9,5,14,1,7,0,4,8],[8,9,5,15,10,6,8,7,4,12],[18,11,11,1,13,16,14,9,5,14],[16,11,4,3,5,11,12,4,15,10],[14,3,9,6,11,3,5,10,11,2],[7,8,12,15,8,5,8,6,3,4],[8,6,3,4],
    earlier_head_eight_example,by decide⟩

#print axioms earlier_head_eight_example
#print axioms earlier_map_head_eight_realizable
end PhaseFortyFourFortyEightHeadEightJointWitness
end UniformCapLeftTailDynamics
