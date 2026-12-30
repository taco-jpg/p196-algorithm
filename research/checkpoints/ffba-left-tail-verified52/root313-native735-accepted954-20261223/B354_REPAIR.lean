import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenEndpointCompatibility

/-! Complete local models for every recorded original Q13 occurrence of B query354.
These explicit algebraic witnesses satisfy the complete phase14 map and both terminal
conditions. They do not assert a realization of the complete returning parent.
No inverse, terminal-prefix checker or census is evaluated. Original ports stay (0,1).
The additional row169 model also retains the complete phase16/18 maps and last-cell data.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFourteenFifteenSameTailTerminalState
open PhaseThirteenFifteenEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFifteenB354CompleteLocalModels

local instance boundedLocalDecidable (Q : List Nat) : Decidable (bounded Q) :=
  List.decidableBAll (fun x : Nat => x ≤ 18) Q

def b354Prefix : List Nat := [12,10,3,5,12,16,10,5,13]

structure CompleteLocalModel (C T W : List Nat) (l b : Nat) : Prop where
  prefix_length : C.length=10
  source_bounded : bounded (C++T)
  image_bounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned (C++T) 0 0)
  target_bounded : bounded (b354Prefix++W)
  source_forward : exitCarry (C++T) 0=0
  source_reverse : exitCarry (C++T).reverse 0=0
  target_forward : exitCarry (b354Prefix++W) 1=1
  target_reverse : exitCarry (b354Prefix++W).reverse 1=1
  lengths : (b354Prefix++W).length+1=(C++T).length
  source_cut : (C++T).take 10=C
  target_cut : (b354Prefix++W).take 9=b354Prefix
  source_tail : (C++T).drop 10=T
  target_tail : (b354Prefix++W).drop 9=W
  source_endpoint : exitCarry T.reverse 0=0
  image_tail :
    (N152CarrySeparation.NeutralRunInverse.aligned (C++T) 0 0).drop 10=
      N152CarrySeparation.NeutralRunInverse.aligned T l 0
  image_endpoint :
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T l 0).reverse 0=1
  target_endpoint : exitCarry W.reverse 1=0
  inlet : phaseThirteenRowInlet (C,0,1)=0
  pad : phaseThirteenRowPad (C,0,1)=0
  complete_map :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (C++T) 0 0)
      0 0 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (C++T) 0 0).reverse 0) 8=
      (11::(b354Prefix++W))++[16]
  complete_residual :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T l 0)
      0 0 0 8=W++[16]
  source_terminal : Terminal16State ((C++T)++[4,10]) 2
  source_tail_terminal : Terminal16State (T++[4,10]) b
  target_terminal : Terminal16State (b354Prefix++W) 4

theorem local_model_68 :
    CompleteLocalModel [2,4,5,10,16,8,4,5,11,14] [7,4] [5,14] 1 5 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[0,4,1,9,7,1,3,2,9,5,2,2,2,8],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[2,2,2,8],0,5,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([2,4,5,10,16,8,4,5,11,14]++[7,4]) 0 0)
      (b354Prefix++[5,14]) (by decide)
    rfl

theorem local_model_70 :
    CompleteLocalModel [2,4,5,10,16,8,8,15,11,4] [5,6,4] [0,4,11] 0 1 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[0,4,1,9,7,1,7,8,3,1,4,2,2,2,8],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[4,2,2,2,8],0,1,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([2,4,5,10,16,8,8,15,11,4]++[5,6,4]) 0 0)
      (b354Prefix++[0,4,11]) (by decide)
    rfl

theorem local_model_71 :
    CompleteLocalModel [2,4,5,10,16,8,8,15,11,9] [8,4] [7,16] 1 6 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[0,4,1,9,7,1,7,8,3,6,2,2,2,8],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[2,2,2,8],0,6,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([2,4,5,10,16,8,8,15,11,9]++[8,4]) 0 0)
      (b354Prefix++[7,16]) (by decide)
    rfl

theorem local_model_158 :
    CompleteLocalModel [2,8,15,10,6,4,4,5,11,14] [7,4] [5,14] 1 5 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[0,8,7,3,3,1,3,2,9,5,2,2,2,8],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[2,2,2,8],0,5,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([2,8,15,10,6,4,4,5,11,14]++[7,4]) 0 0)
      (b354Prefix++[5,14]) (by decide)
    rfl

theorem local_model_160 :
    CompleteLocalModel [2,8,15,10,6,4,8,15,11,4] [5,6,4] [0,4,11] 0 1 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[0,8,7,3,3,1,7,8,3,1,4,2,2,2,8],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[4,2,2,2,8],0,1,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([2,8,15,10,6,4,8,15,11,4]++[5,6,4]) 0 0)
      (b354Prefix++[0,4,11]) (by decide)
    rfl

theorem local_model_161 :
    CompleteLocalModel [2,8,15,10,6,4,8,15,11,9] [8,4] [7,16] 1 6 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[0,8,7,3,3,1,7,8,3,6,2,2,2,8],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[2,2,2,8],0,6,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([2,8,15,10,6,4,8,15,11,9]++[8,4]) 0 0)
      (b354Prefix++[7,16]) (by decide)
    rfl

theorem local_model_169 :
    CompleteLocalModel [2,8,15,14,11,13,13,10,11,9] [6,4] [3,12] 1 4 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[0,8,7,7,4,9,4,6,5,4,2,2,2,8],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[2,2,2,8],0,4,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([2,8,15,14,11,13,13,10,11,9]++[6,4]) 0 0)
      (b354Prefix++[3,12]) (by decide)
    rfl

theorem local_model_212 :
    CompleteLocalModel [6,14,0,10,16,8,4,5,11,14] [7,4] [5,14] 1 5 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[4,9,10,18,16,10,12,11,18,14,11,11,11,17],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[2,2,2,8],0,5,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([6,14,0,10,16,8,4,5,11,14]++[7,4]) 0 0)
      (b354Prefix++[5,14]) (by decide)
    rfl

theorem local_model_214 :
    CompleteLocalModel [6,14,0,10,16,8,8,15,11,4] [5,6,4] [0,4,11] 0 1 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[4,9,10,18,16,10,16,17,12,10,13,11,11,11,17],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[4,2,2,2,8],0,1,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([6,14,0,10,16,8,8,15,11,4]++[5,6,4]) 0 0)
      (b354Prefix++[0,4,11]) (by decide)
    rfl

theorem local_model_215 :
    CompleteLocalModel [6,14,0,10,16,8,8,15,11,9] [8,4] [7,16] 1 6 := by
  refine
    { prefix_length := by rfl
      source_bounded := by decide
      image_bounded := by decide
      target_bounded := by decide
      source_forward := by rfl
      source_reverse := by rfl
      target_forward := by rfl
      target_reverse := by rfl
      lengths := by rfl
      source_cut := by rfl
      target_cut := by rfl
      source_tail := by rfl
      target_tail := by rfl
      source_endpoint := by rfl
      image_tail := by rfl
      image_endpoint := by rfl
      target_endpoint := by rfl
      inlet := by rfl
      pad := by rfl
      complete_map := by rfl
      complete_residual := by rfl
      source_terminal := ?_
      source_tail_terminal := ?_
      target_terminal := ?_ }
  · exact ⟨[4,9,10,18,16,10,16,17,12,15,11,11,11,17],0,2,by decide,by decide,rfl,rfl⟩
  · exact ⟨[2,2,2,8],0,6,by decide,by decide,rfl,rfl⟩
  · apply phase14_same_tail_terminal16
      (N152CarrySeparation.NeutralRunInverse.aligned ([6,14,0,10,16,8,8,15,11,9]++[8,4]) 0 0)
      (b354Prefix++[7,16]) (by decide)
    rfl

def model169B : List Nat := b354Prefix++[3,12]
def model169D : List Nat := [6,1,7,11,5,14,1,12,6,8,5]
def model169E : List Nat := [9,7,8,9,7,10,6,4,9,14,13,10]
def model169U : List Nat := [9,15,16,18,15,0,13,9,9,9,8,2]
def model169S : List Nat := [13,5,13,16,15,6,4,3,9,9,18,10]

theorem model169_complete_phase16_phase18 :
    N152CarrySeparation.NeutralRunInverse.aligned model169B 1 1=model169D ∧
    paddedScan model169D 0 1 (3+exitCarry model169D.reverse 1) 4=model169E ∧
    N152CarrySeparation.NeutralRunInverse.aligned model169E 1 1=model169U ∧
    paddedScan model169U 0 0 (3+exitCarry model169U.reverse 0) 2=model169S++[4] ∧
    bounded model169D ∧ bounded model169E ∧ bounded model169U ∧ bounded model169S ∧
    model169B.getLastD 0=12 ∧ exitCarry model169B.dropLast 1=0 ∧
    model169E.getLastD 0=10 ∧ exitCarry model169E.dropLast 1=1 ∧
    exitCarry model169E 1=1 ∧ exitCarry model169E.reverse 1=0 ∧
    exitCarry model169S 1=1 ∧ exitCarry model169S.reverse 1=1 := by
  decide

def originalRows : List (List Nat × Nat × Nat) :=
  [([2,4,5,10,16,8,4,5,11,14],0,1),
   ([2,4,5,10,16,8,8,15,11,4],0,1),
   ([2,4,5,10,16,8,8,15,11,9],0,1),
   ([2,8,15,10,6,4,4,5,11,14],0,1),
   ([2,8,15,10,6,4,8,15,11,4],0,1),
   ([2,8,15,10,6,4,8,15,11,9],0,1),
   ([2,8,15,14,11,13,13,10,11,9],0,1),
   ([6,14,0,10,16,8,4,5,11,14],0,1),
   ([6,14,0,10,16,8,8,15,11,4],0,1),
   ([6,14,0,10,16,8,8,15,11,9],0,1)]

theorem every_original_row_has_complete_local_model
    (row : List Nat × Nat × Nat) (hRow : row∈originalRows) :
    ∃ T W l b, CompleteLocalModel row.1 T W l b ∧ row.2=(0,1) := by
  simp only [originalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[7,4],[5,14],1,5,local_model_68,rfl⟩
  · exact ⟨[5,6,4],[0,4,11],0,1,local_model_70,rfl⟩
  · exact ⟨[8,4],[7,16],1,6,local_model_71,rfl⟩
  · exact ⟨[7,4],[5,14],1,5,local_model_158,rfl⟩
  · exact ⟨[5,6,4],[0,4,11],0,1,local_model_160,rfl⟩
  · exact ⟨[8,4],[7,16],1,6,local_model_161,rfl⟩
  · exact ⟨[6,4],[3,12],1,4,local_model_169,rfl⟩
  · exact ⟨[7,4],[5,14],1,5,local_model_212,rfl⟩
  · exact ⟨[5,6,4],[0,4,11],0,1,local_model_214,rfl⟩
  · exact ⟨[8,4],[7,16],1,6,local_model_215,rfl⟩

#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.boundedLocalDecidable
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_68
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_70
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_71
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_158
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_160
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_161
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_169
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_212
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_214
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.local_model_215
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.model169_complete_phase16_phase18
#print axioms UniformCapLeftTailDynamics.PhaseFifteenB354CompleteLocalModels.every_original_row_has_complete_local_model
end PhaseFifteenB354CompleteLocalModels
end UniformCapLeftTailDynamics
