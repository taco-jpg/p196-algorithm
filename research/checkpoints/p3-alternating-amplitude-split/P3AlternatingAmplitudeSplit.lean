import SingletonRelay
namespace Fusion196.P3AlternatingAmplitudeSplit
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def seg (t i:Nat):List Nat:=((([[[15,11,10,8,9,10,8,9,10,8,9,10,8,9],[10,8,9],[10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,12,6,9,10,8,9],[12,6,9,10,8,9],[12,6,9,10,8,9,12,6,9,10,8,9,10,8,9,10,8,9],[10,8,9],[10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9]],[[6,8,3,9,18,0,9,18,0,9,18,0,9,18],[0,9,18],[0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,2,9,16,0,9,18],[2,9,16,0,9,18],[2,9,16,0,9,18,2,9,16,0,9,18,0,9,18,0,9,18],[0,9,18],[0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0]],[[12,16,7,9,16,2,9,16,2,9,16,2,9,16],[2,9,16],[2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,6,9,12,2,9,16],[6,9,12,2,9,16],[6,9,12,2,9,16,6,9,12,2,9,16,2,9,16,2,9,16],[2,9,16],[2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,1]],[[3,10,14,17,6,9,12,6,9,12,6,9,12,6],[9,12,6],[9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,13,16,2,5,12,6],[13,16,2,5,12,6],[13,16,2,5,12,6,13,16,2,5,12,6,9,12,6,9,12,6],[9,12,6],[9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,8]],[[7,1,10,15,14,9,4,14,9,4,14,9,4,14],[9,4,14],[9,4,14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,14,7,13,5,11,4,14],[7,13,5,11,4,14],[7,13,5,11,4,14,7,13,5,11,4,14,9,4,14,9,4,14],[9,4,14],[9,4,14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,13,16]],[[14,3,1,12,9,9,10,8,9,10,8,9,10,8],[9,10,8],[9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,16,6,12,2,10,8],[16,6,12,2,10,8],[16,6,12,2,10,8,16,6,12,2,10,8,9,10,8,9,10,8],[9,10,8],[9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,7,13]],[[5,8,4,4,3,0,1,9,18,0,9,18,0,9],[18,0,9],[18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,15,13,9,5,3,9],[15,13,9,5,3,9],[15,13,9,5,3,9,15,13,9,5,3,9,18,0,9,18,0,9],[18,0,9],[18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,8,11,5]],[[10,16,8,8,6,0,3,9,16,2,9,16,2,9],[16,2,9],[16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,11,7,9,11,7,9],[11,7,9,11,7,9],[11,7,9,11,7,9,11,7,9,11,7,9,16,2,9,16,2,9],[16,2,9],[16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,1,17,2,11]],[[1,8,15,16,14,6,3,13,6,9,12,6,9,12],[6,9,12],[6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,1,9,17,1,9,17],[1,9,17,1,9,17],[1,9,17,1,9,17,1,9,17,1,9,17,6,9,12,6,9,12],[6,9,12],[6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,8,9,10,4]],[[2,17,11,14,9,13,7,6,14,9,4,14,9,4],[14,9,4],[14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,4,9,14,4,9,14],[4,9,14,4,9,14],[4,9,14,4,9,14,4,9,14,4,9,14,14,9,4,14,9,4],[14,9,4],[14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,13,17,9,0,9]],[[5,15,4,10,0,7,15,13,8,9,10,8,9,10],[8,9,10],[8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,9,9,9,8,10,9,8],[10,9,8,10,9,8],[10,9,8,10,9,8,10,9,8,10,9,9,9,9,10,8,9,10],[8,9,10],[8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,7,15,9,1,18]],[[11,10,10,0,1,15,11,7,18,9,0,18,9,0],[18,9,0],[18,9,0,18,9,0,18,9,0,18,9,0,18,9,0,17,18,18,18,18,17,0,9,18],[0,9,18,0,9,18],[0,9,18,0,9,18,0,9,18,1,0,0,0,0,1,18,9,0],[18,9,0],[18,9,0,18,9,0,18,9,0,18,9,0,18,9,0,18,9,0,16,10,9,4,17]]]:List (List (List Nat))).getD t []).getD i [])
def center (t:Nat):Option Nat:=([some 10,none,none,some 2,some 4,some 10,none,none,some 4,some 8,some 16,some 14]:List (Option Nat)).getD t none
def row (t u w v:Nat):Word:=⟨seg t 0++copies (seg t 1) u++seg t 2++copies (seg t 3) w++seg t 4++copies (seg t 5) v++seg t 6,center t⟩
def tailOut (t:Nat):List Nat:=([[0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18],[2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,1],[9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,8],[9,4,14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,13,16],[9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,7,13],[18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,9,18,0,8,11],[16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,2,9,16,1,17,2,11],[6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,6,8,9,10,4],[14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,14,9,4,13,17,9,0,9],[8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,8,9,10,7,15,9,1,18],[18,9,0,18,9,0,18,9,0,18,9,0,18,9,0,18,9,0,16,10,9,4,17]]:List (List Nat)).getD t []
theorem w0_0:Walk (initial 1) (⟨1,0,1,0,true⟩ : State) (seg 0 0) (seg 1 0):=
  check_sound _ _ _ _ (([36,32,20,19,10,20,19,10,20,19,10,20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_1:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 1) (seg 1 1):=
  check_sound _ _ _ _ (([20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_2:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 2) (seg 1 2):=
  check_sound _ _ _ _ (([20,19,10,20,19,10,20,19,10,20,19,10,20,19,10,20,19,10,22,17,10,20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_3:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 3) (seg 1 3):=
  check_sound _ _ _ _ (([22,17,10,20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_4:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 4) (seg 1 4):=
  check_sound _ _ _ _ (([22,17,10,20,19,10,22,17,10,20,19,10,20,19,10,20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_5:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 5) (seg 1 5):=
  check_sound _ _ _ _ (([20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_6:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 6) (tailOut 0):=
  check_sound _ _ _ _ (([20,19,10,20,19,10,20,19,10,20,19,10,20,19,10,20,19,10,20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem step0 (u w v:Nat):CompleteStep (row 0 u w v) (row 1 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w0_0 (repeatWalk w0_1 u)) w0_2) (repeatWalk w0_3 w)) w0_4) (repeatWalk w0_5 v)) w0_6
  refine ⟨1,(⟨1,0,1,0,true⟩ : State),seg 1 0++copies (seg 1 1) u++seg 1 2++copies (seg 1 3) w++seg 1 4++copies (seg 1 5) v++tailOut 0,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨1,0,1,0,true⟩ : State) (center 0)
    decide +kernel
  · have ht:tailOut 0++(terminalExtra (⟨1,0,1,0,true⟩ : State) (center 0)).toList=seg 1 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,0,1,0,true⟩ : State) (center 0)=center 1
    decide +kernel
theorem w1_0:Walk (initial 0) (⟨0,1,0,-1,true⟩ : State) (seg 1 0) (seg 2 0):=
  check_sound _ _ _ _ (([0,0,10,10,20,10,10,20,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 1 1) (seg 2 1):=
  check_sound _ _ _ _ (([10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_2:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 1 2) (seg 2 2):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_3:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 1 3) (seg 2 3):=
  check_sound _ _ _ _ (([10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_4:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 1 4) (seg 2 4):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_5:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 1 5) (seg 2 5):=
  check_sound _ _ _ _ (([10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_6:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 1 6) (tailOut 1):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step1 (u w v:Nat):CompleteStep (row 1 u w v) (row 2 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w1_0 (repeatWalk w1_1 u)) w1_2) (repeatWalk w1_3 w)) w1_4) (repeatWalk w1_5 v)) w1_6
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 2 0++copies (seg 2 1) u++seg 2 2++copies (seg 2 3) w++seg 2 4++copies (seg 2 5) v++tailOut 1,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 1)
    decide +kernel
  · have ht:tailOut 1++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 1)).toList=seg 2 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 1)=center 2
    decide +kernel
theorem w2_0:Walk (initial 1) (⟨1,1,0,6,true⟩ : State) (seg 2 0) (seg 3 0):=
  check_sound _ _ _ _ (([33,26,18,10,26,13,10,26,13,10,26,13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_1:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 2 1) (seg 3 1):=
  check_sound _ _ _ _ (([13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_2:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 2 2) (seg 3 2):=
  check_sound _ _ _ _ (([13,10,26,13,10,26,13,10,26,13,10,26,13,10,26,13,10,26,17,10,22,13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_3:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 2 3) (seg 3 3):=
  check_sound _ _ _ _ (([17,10,22,13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_4:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 2 4) (seg 3 4):=
  check_sound _ _ _ _ (([17,10,22,13,10,26,17,10,22,13,10,26,13,10,26,13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_5:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 2 5) (seg 3 5):=
  check_sound _ _ _ _ (([13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_6:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,0,0,1,true⟩ : State) (seg 2 6) (tailOut 2):=
  check_sound _ _ _ _ (([13,10,26,13,10,26,13,10,26,13,10,26,13,10,26,13,10,26,13,10,26,1]:List Nat).map (decode 1)) (by decide +kernel)
theorem step2 (u w v:Nat):CompleteStep (row 2 u w v) (row 3 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w2_0 (repeatWalk w2_1 u)) w2_2) (repeatWalk w2_3 w)) w2_4) (repeatWalk w2_5 v)) w2_6
  refine ⟨1,(⟨1,0,0,1,true⟩ : State),seg 3 0++copies (seg 3 1) u++seg 3 2++copies (seg 3 3) w++seg 3 4++copies (seg 3 5) v++tailOut 2,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨1,0,0,1,true⟩ : State) (center 2)
    decide +kernel
  · have ht:tailOut 2++(terminalExtra (⟨1,0,0,1,true⟩ : State) (center 2)).toList=seg 3 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,0,0,1,true⟩ : State) (center 2)=center 3
    decide +kernel
theorem w3_0:Walk (initial 0) (⟨0,0,1,-1,true⟩ : State) (seg 3 0) (seg 4 0):=
  check_sound _ _ _ _ (([10,30,30,20,10,10,20,10,10,20,10,10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_1:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 3 1) (seg 4 1):=
  check_sound _ _ _ _ (([10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_2:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 3 2) (seg 4 2):=
  check_sound _ _ _ _ (([10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,30,20,0,10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 3 3) (seg 4 3):=
  check_sound _ _ _ _ (([30,20,0,10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_4:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 3 4) (seg 4 4):=
  check_sound _ _ _ _ (([30,20,0,10,20,10,30,20,0,10,20,10,10,20,10,10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_5:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 3 5) (seg 4 5):=
  check_sound _ _ _ _ (([10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_6:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 3 6) (tailOut 3):=
  check_sound _ _ _ _ (([10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step3 (u w v:Nat):CompleteStep (row 3 u w v) (row 4 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w3_0 (repeatWalk w3_1 u)) w3_2) (repeatWalk w3_3 w)) w3_4) (repeatWalk w3_5 v)) w3_6
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 4 0++copies (seg 4 1) u++seg 4 2++copies (seg 4 3) w++seg 4 4++copies (seg 4 5) v++tailOut 3,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 3)
    decide +kernel
  · have ht:tailOut 3++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 3)).toList=seg 4 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 3)=center 4
    decide +kernel
theorem w4_0:Walk (initial 0) (⟨0,1,0,-1,true⟩ : State) (seg 4 0) (seg 5 0):=
  check_sound _ _ _ _ (([0,10,30,30,20,20,10,20,20,10,20,20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 1) (seg 5 1):=
  check_sound _ _ _ _ (([20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_2:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 2) (seg 5 2):=
  check_sound _ _ _ _ (([20,10,20,20,10,20,20,10,20,20,10,20,20,10,20,20,10,20,10,20,10,20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_3:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 3) (seg 5 3):=
  check_sound _ _ _ _ (([10,20,10,20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_4:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 4) (seg 5 4):=
  check_sound _ _ _ _ (([10,20,10,20,10,20,10,20,10,20,10,20,20,10,20,20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_5:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 5) (seg 5 5):=
  check_sound _ _ _ _ (([20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_6:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 6) (tailOut 4):=
  check_sound _ _ _ _ (([20,10,20,20,10,20,20,10,20,20,10,20,20,10,20,20,10,20,20,10,30,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem step4 (u w v:Nat):CompleteStep (row 4 u w v) (row 5 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w4_0 (repeatWalk w4_1 u)) w4_2) (repeatWalk w4_3 w)) w4_4) (repeatWalk w4_5 v)) w4_6
  refine ⟨0,(⟨0,1,0,-1,true⟩ : State),seg 5 0++copies (seg 5 1) u++seg 5 2++copies (seg 5 3) w++seg 5 4++copies (seg 5 5) v++tailOut 4,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,1,0,-1,true⟩ : State) (center 4)
    decide +kernel
  · have ht:tailOut 4++(terminalExtra (⟨0,1,0,-1,true⟩ : State) (center 4)).toList=seg 5 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,1,0,-1,true⟩ : State) (center 4)=center 5
    decide +kernel
theorem w5_0:Walk (initial 1) (⟨1,0,1,9,true⟩ : State) (seg 5 0) (seg 6 0):=
  check_sound _ _ _ _ (([24,3,12,33,30,30,20,19,10,20,19,10,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_1:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,0,1,9,true⟩ : State) (seg 5 1) (seg 6 1):=
  check_sound _ _ _ _ (([10,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_2:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,0,1,9,true⟩ : State) (seg 5 2) (seg 6 2):=
  check_sound _ _ _ _ (([10,20,19,10,20,19,10,20,19,10,20,19,10,20,19,10,20,19,26,17,22,13,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_3:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,0,1,9,true⟩ : State) (seg 5 3) (seg 6 3):=
  check_sound _ _ _ _ (([26,17,22,13,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_4:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,0,1,9,true⟩ : State) (seg 5 4) (seg 6 4):=
  check_sound _ _ _ _ (([26,17,22,13,20,19,26,17,22,13,20,19,10,20,19,10,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_5:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,0,1,9,true⟩ : State) (seg 5 5) (seg 6 5):=
  check_sound _ _ _ _ (([10,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_6:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,1,1,4,true⟩ : State) (seg 5 6) (tailOut 5):=
  check_sound _ _ _ _ (([10,20,19,10,20,19,10,20,19,10,20,19,10,20,19,10,20,19,10,20,18,34]:List Nat).map (decode 1)) (by decide +kernel)
theorem step5 (u w v:Nat):CompleteStep (row 5 u w v) (row 6 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w5_0 (repeatWalk w5_1 u)) w5_2) (repeatWalk w5_3 w)) w5_4) (repeatWalk w5_5 v)) w5_6
  refine ⟨1,(⟨1,1,1,4,true⟩ : State),seg 6 0++copies (seg 6 1) u++seg 6 2++copies (seg 6 3) w++seg 6 4++copies (seg 6 5) v++tailOut 5,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨1,1,1,4,true⟩ : State) (center 5)
    decide +kernel
  · have ht:tailOut 5++(terminalExtra (⟨1,1,1,4,true⟩ : State) (center 5)).toList=seg 6 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,1,1,4,true⟩ : State) (center 5)=center 6
    decide +kernel
theorem w6_0:Walk (initial 0) (⟨0,0,1,-1,true⟩ : State) (seg 6 0) (seg 7 0):=
  check_sound _ _ _ _ (([0,0,0,0,0,0,10,10,20,10,10,20,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_1:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 6 1) (seg 7 1):=
  check_sound _ _ _ _ (([20,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_2:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 6 2) (seg 7 2):=
  check_sound _ _ _ _ (([20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,30,20,20,0,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 6 3) (seg 7 3):=
  check_sound _ _ _ _ (([30,20,20,0,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_4:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 6 4) (seg 7 4):=
  check_sound _ _ _ _ (([30,20,20,0,10,10,30,20,20,0,10,10,20,10,10,20,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_5:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 6 5) (seg 7 5):=
  check_sound _ _ _ _ (([20,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_6:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 6 6) (tailOut 6):=
  check_sound _ _ _ _ (([20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,0,10,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step6 (u w v:Nat):CompleteStep (row 6 u w v) (row 7 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w6_0 (repeatWalk w6_1 u)) w6_2) (repeatWalk w6_3 w)) w6_4) (repeatWalk w6_5 v)) w6_6
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 7 0++copies (seg 7 1) u++seg 7 2++copies (seg 7 3) w++seg 7 4++copies (seg 7 5) v++tailOut 6,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 6)
    decide +kernel
  · have ht:tailOut 6++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 6)).toList=seg 7 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 6)=center 7
    decide +kernel
theorem w7_0:Walk (initial 1) (⟨1,0,1,0,true⟩ : State) (seg 7 0) (seg 8 0):=
  check_sound _ _ _ _ (([31,26,8,8,6,0,14,10,26,13,10,26,13,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w7_1:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 7 1) (seg 8 1):=
  check_sound _ _ _ _ (([26,13,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w7_2:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 7 2) (seg 8 2):=
  check_sound _ _ _ _ (([26,13,10,26,13,10,26,13,10,26,13,10,26,13,10,26,13,10,21,18,10,21,18,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w7_3:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 7 3) (seg 8 3):=
  check_sound _ _ _ _ (([21,18,10,21,18,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w7_4:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 7 4) (seg 8 4):=
  check_sound _ _ _ _ (([21,18,10,21,18,10,21,18,10,21,18,10,26,13,10,26,13,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w7_5:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 7 5) (seg 8 5):=
  check_sound _ _ _ _ (([26,13,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w7_6:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,1,1,2,true⟩ : State) (seg 7 6) (tailOut 7):=
  check_sound _ _ _ _ (([26,13,10,26,13,10,26,13,10,26,13,10,26,13,10,26,13,10,26,12,27,13,32]:List Nat).map (decode 1)) (by decide +kernel)
theorem step7 (u w v:Nat):CompleteStep (row 7 u w v) (row 8 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w7_0 (repeatWalk w7_1 u)) w7_2) (repeatWalk w7_3 w)) w7_4) (repeatWalk w7_5 v)) w7_6
  refine ⟨1,(⟨1,1,1,2,true⟩ : State),seg 8 0++copies (seg 8 1) u++seg 8 2++copies (seg 8 3) w++seg 8 4++copies (seg 8 5) v++tailOut 7,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨1,1,1,2,true⟩ : State) (center 7)
    decide +kernel
  · have ht:tailOut 7++(terminalExtra (⟨1,1,1,2,true⟩ : State) (center 7)).toList=seg 8 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,1,1,2,true⟩ : State) (center 7)=center 8
    decide +kernel
theorem w8_0:Walk (initial 0) (⟨0,1,0,-1,true⟩ : State) (seg 8 0) (seg 9 0):=
  check_sound _ _ _ _ (([0,10,30,30,20,0,10,20,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w8_1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 8 1) (seg 9 1):=
  check_sound _ _ _ _ (([10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w8_2:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 8 2) (seg 9 2):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w8_3:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 8 3) (seg 9 3):=
  check_sound _ _ _ _ (([10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w8_4:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 8 4) (seg 9 4):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w8_5:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 8 5) (seg 9 5):=
  check_sound _ _ _ _ (([10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w8_6:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 8 6) (tailOut 8):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,0,10,10,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step8 (u w v:Nat):CompleteStep (row 8 u w v) (row 9 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w8_0 (repeatWalk w8_1 u)) w8_2) (repeatWalk w8_3 w)) w8_4) (repeatWalk w8_5 v)) w8_6
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 9 0++copies (seg 9 1) u++seg 9 2++copies (seg 9 3) w++seg 9 4++copies (seg 9 5) v++tailOut 8,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 8)
    decide +kernel
  · have ht:tailOut 8++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 8)).toList=seg 9 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 8)=center 9
    decide +kernel
theorem w9_0:Walk (initial 0) (⟨0,0,1,-1,true⟩ : State) (seg 9 0) (seg 10 0):=
  check_sound _ _ _ _ (([10,30,30,30,30,20,0,10,20,20,10,20,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w9_1:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 9 1) (seg 10 1):=
  check_sound _ _ _ _ (([20,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w9_2:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 9 2) (seg 10 2):=
  check_sound _ _ _ _ (([20,20,10,20,20,10,20,20,10,20,20,10,20,20,10,20,20,0,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w9_3:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 9 3) (seg 10 3):=
  check_sound _ _ _ _ (([10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w9_4:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 9 4) (seg 10 4):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,30,20,20,10,20,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w9_5:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 9 5) (seg 10 5):=
  check_sound _ _ _ _ (([20,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w9_6:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 9 6) (tailOut 9):=
  check_sound _ _ _ _ (([20,20,10,20,20,10,20,20,10,20,20,10,20,20,10,20,20,10,30,20,20,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step9 (u w v:Nat):CompleteStep (row 9 u w v) (row 10 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w9_0 (repeatWalk w9_1 u)) w9_2) (repeatWalk w9_3 w)) w9_4) (repeatWalk w9_5 v)) w9_6
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 10 0++copies (seg 10 1) u++seg 10 2++copies (seg 10 3) w++seg 10 4++copies (seg 10 5) v++tailOut 9,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 9)
    decide +kernel
  · have ht:tailOut 9++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 9)).toList=seg 10 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 9)=center 10
    decide +kernel
theorem w10_0:Walk (initial 0) (⟨0,1,0,-1,true⟩ : State) (seg 10 0) (seg 11 0):=
  check_sound _ _ _ _ (([10,20,10,20,0,10,30,20,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w10_1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 10 1) (seg 11 1):=
  check_sound _ _ _ _ (([10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w10_2:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 10 2) (seg 11 2):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,0,0,0,0,0,10,20,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w10_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 10 3) (seg 11 3):=
  check_sound _ _ _ _ (([20,20,10,20,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w10_4:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 10 4) (seg 11 4):=
  check_sound _ _ _ _ (([20,20,10,20,20,10,20,20,10,30,30,30,30,30,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w10_5:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 10 5) (seg 11 5):=
  check_sound _ _ _ _ (([10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w10_6:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (seg 10 6) (tailOut 10):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,10,20,10,20,20,10,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem step10 (u w v:Nat):CompleteStep (row 10 u w v) (row 11 u w v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk w10_0 (repeatWalk w10_1 u)) w10_2) (repeatWalk w10_3 w)) w10_4) (repeatWalk w10_5 v)) w10_6
  refine ⟨0,(⟨0,1,1,-1,true⟩ : State),seg 11 0++copies (seg 11 1) u++seg 11 2++copies (seg 11 3) w++seg 11 4++copies (seg 11 5) v++tailOut 10,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,1,1,-1,true⟩ : State) (center 10)
    decide +kernel
  · have ht:tailOut 10++(terminalExtra (⟨0,1,1,-1,true⟩ : State) (center 10)).toList=seg 11 6:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,1,1,-1,true⟩ : State) (center 10)=center 11
    decide +kernel
def A : List Nat:=[10,8,9]
def B : List Nat:=[12,6,9]
def U : List Nat:=[18,9,0]
def V : List Nat:=[0,9,18]
theorem copies_add (a:List Nat) (n m:Nat):
 copies a (n+m)=copies a n++copies a m:=by
 induction n with
 | zero=>simp [copies]
 | succ n ih=>simp only [Nat.succ_add,copies,ih,List.append_assoc]
theorem copies_double (a:List Nat) (n:Nat):
 copies (copies a 2) n=copies a (2*n):=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [copies,Nat.mul_succ,Nat.add_comm (2*n) 2,copies_add,ih]
theorem source_shape (u w v:Nat):
 (row 0 u w v).pairs=[15,11]++copies A (u+10)++copies (B++A) (w+2)++B++copies A (v+10):=by
 have h1:copies A (u+10)=copies A 4++copies A u++copies A 6:=by
   rw [show u+10=4+u+6 by omega,copies_add,copies_add]
 have h2:copies (B++A) (w+2)=copies (B++A) 1++copies (B++A) w++copies (B++A) 1:=by
   rw [show w+2=1+w+1 by omega,copies_add,copies_add]
 have h3:copies A (v+10)=copies A 3++copies A v++copies A 7:=by
   rw [show v+10=3+v+7 by omega,copies_add,copies_add]
 rw [h1,h2,h3]
 simp only [row,List.append_assoc]
 rfl
theorem target_shape (u w v:Nat):
 (row 11 u w v).pairs=[11,10,10,0,1,15,11,7]++copies U (u+7)++[17,18,18,18,18,17]++copies V (2*w+4)++[1,0,0,0,0,1]++copies U (v+7)++[16,10,9,4,17]:=by
 have h1:copies U (u+7)=copies U 2++copies U u++copies U 5:=by
   rw [show u+7=2+u+5 by omega,copies_add,copies_add]
 have h2:copies V (2*w+4)=copies V 1++copies (copies V 2) w++copies V 3:=by
   rw [copies_double,show 2*w+4=1+2*w+3 by omega,copies_add,copies_add]
 have h3:copies U (v+7)=copies U 1++copies U v++copies U 6:=by
   rw [show v+7=1+v+6 by omega,copies_add,copies_add]
 rw [h1,h2,h3]
 simp only [row,List.append_assoc]
 rfl
theorem safe_row (t u w v:Nat) (ht:t<12):
 ∃x:Nat,x∈(row t u w v).pairs∧9<x∧x≠11:=by
  have hh:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10∨t=11:=by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨15,?_,by decide,by decide⟩
    have h:15∈seg 0 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨18,?_,by decide,by decide⟩
    have h:18∈seg 1 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨12,?_,by decide,by decide⟩
    have h:12∈seg 2 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨10,?_,by decide,by decide⟩
    have h:10∈seg 3 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨10,?_,by decide,by decide⟩
    have h:10∈seg 4 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨14,?_,by decide,by decide⟩
    have h:14∈seg 5 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨18,?_,by decide,by decide⟩
    have h:18∈seg 6 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨10,?_,by decide,by decide⟩
    have h:10∈seg 7 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨15,?_,by decide,by decide⟩
    have h:15∈seg 8 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨17,?_,by decide,by decide⟩
    have h:17∈seg 9 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨15,?_,by decide,by decide⟩
    have h:15∈seg 10 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨10,?_,by decide,by decide⟩
    have h:10∈seg 11 0:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
#print axioms source_shape
#print axioms target_shape
#print axioms safe_row
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms step4
#print axioms step5
#print axioms step6
#print axioms step7
#print axioms step8
#print axioms step9
#print axioms step10
end Fusion196.P3AlternatingAmplitudeSplit
