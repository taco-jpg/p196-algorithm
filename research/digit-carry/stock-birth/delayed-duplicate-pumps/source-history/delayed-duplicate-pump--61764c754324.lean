import SingletonRelay
namespace Fusion196.DelayedDuplicatePump
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repSum)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def seg (t i:Nat):List Nat:=((([[[10,0,7,9,14,6,7,5,5,2],[1,2,0,3,0,7,3,9,4,6,7,5,5,2],[1,1,9,8,5,1,4,9,3,2,0,0,2,3,9,4,1,5,8,9,1,1,2],[5,5,7,6,4,9,3,7,0,3,0,2,1,2],[5,5,7,6,14,9,7,0,10]],[[1,1,7,17,4,11,13,12,10,7],[3,3,2,3,3,7,10,12,13,10,13,12,10,7],[3,2,10,17,13,6,5,13,12,5,2,0,2,5,12,13,5,6,13,17,10,2,3],[7,10,12,13,10,13,12,10,7,3,3,2,3,3],[7,10,12,13,11,4,17,7,1]],[[2,2,15,14,10,3,8,6,1,15],[6,6,4,6,6,15,1,6,8,2,8,6,1,15],[6,5,1,16,7,13,11,7,5,11,4,0,4,11,5,7,11,13,7,16,1,5,6],[15,1,6,8,2,8,6,1,15,6,6,4,6,6],[15,1,6,8,3,10,14,15,2]],[[4,5,11,10,1,7,16,12,3,10],[13,12,8,12,13,10,3,12,16,4,16,12,3,10],[13,10,3,12,16,7,3,15,11,2,9,0,9,2,11,15,3,7,16,12,3,10,13],[10,3,12,16,4,16,12,3,10,13,12,8,12,13],[10,3,12,16,7,1,10,11,5]],[[8,11,3,1,3,15,13,5,8,1],[8,5,18,5,8,1,8,5,13,10,13,5,8,1],[8,1,8,5,13,15,7,11,3,5,18,0,18,5,3,11,7,15,13,5,8,1,8],[1,8,5,13,10,13,5,8,1,8,5,18,5,8],[1,8,5,13,15,3,1,3,11]],[[17,2,7,2,7,11,7,11,16,2],[16,11,16,11,16,2,16,11,7,2,7,11,16,2],[16,2,16,11,7,11,16,2,7,11,16,2,16,11,7,2,16,11,7,11,16,2,16],[2,16,11,7,2,7,11,16,2,16,11,16,11,16],[2,16,11,7,11,7,2,7,3]],[[8,10,9,9,9,9,9,9,9,9],[9,9,9,9,9,9,9,9,9,9,9,9,9,9],[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],[9,9,9,9,9,9,9,9,9,9,9,9,9,9],[9,9,9,9,9,9,9,9,10,8]],[[17,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,17]]]:List (List (List Nat))).getD t []).getD i [])
def center (t:Nat):Option Nat:=([none,some 2,some 4,some 8,some 16,some 14,none,none]:List (Option Nat)).getD t none
def row (t k:Nat):Word:=⟨seg t 0++copies (seg t 1) k++seg t 2++copies (seg t 3) k++seg t 4,center t⟩
def tailOut (t:Nat):List Nat:=([[7,10,12,13,11,4,17,7,1],[15,1,6,8,3,10,14,15,2],[10,3,12,16,7,1,10,11,5],[1,8,5,13,15,3,1,3,11],[2,16,11,7,11,7,2,7,3],[9,9,9,9,9,9,9,9,10],[0,0,0,0,0,0,0,0,1,17]]:List (List Nat)).getD t []
theorem w0_0:Walk (initial 1) (⟨1,0,0,2,true⟩ : State) (seg 0 0) (seg 1 0):=
  check_sound _ _ _ _ (([20,0,18,10,24,6,7,5,5,2]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_1:Walk (⟨1,0,0,2,true⟩ : State) (⟨1,0,0,2,true⟩ : State) (seg 0 1) (seg 1 1):=
  check_sound _ _ _ _ (([1,2,0,3,0,7,3,9,4,6,7,5,5,2]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_2:Walk (⟨1,0,0,2,true⟩ : State) (⟨1,0,0,2,true⟩ : State) (seg 0 2) (seg 1 2):=
  check_sound _ _ _ _ (([1,1,9,8,5,1,4,9,3,2,0,0,2,3,9,4,1,5,8,9,1,1,2]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_3:Walk (⟨1,0,0,2,true⟩ : State) (⟨1,0,0,2,true⟩ : State) (seg 0 3) (seg 1 3):=
  check_sound _ _ _ _ (([5,5,7,6,4,9,3,7,0,3,0,2,1,2]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_4:Walk (⟨1,0,0,2,true⟩ : State) (⟨1,1,1,1,true⟩ : State) (seg 0 4) (tailOut 0):=
  check_sound _ _ _ _ (([5,5,7,17,24,29,7,11,31]:List Nat).map (decode 1)) (by decide +kernel)
theorem step0 (k:Nat):CompleteStep (row 0 k) (row 1 k):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w0_0 (repeatWalk w0_1 k)) w0_2) (repeatWalk w0_3 k)) w0_4
  refine ⟨1,(⟨1,1,1,1,true⟩ : State),seg 1 0++copies (seg 1 1) k++seg 1 2++copies (seg 1 3) k++tailOut 0,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨1,1,1,1,true⟩ : State) (center 0)
    decide +kernel
  · have ht:tailOut 0++(terminalExtra (⟨1,1,1,1,true⟩ : State) (center 0)).toList=seg 1 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,1,1,1,true⟩ : State) (center 0)=center 1
    decide +kernel
theorem w1_0:Walk (initial 0) (⟨0,0,0,-1,true⟩ : State) (seg 1 0) (seg 2 0):=
  check_sound _ _ _ _ (([0,0,10,20,10,30,30,30,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_1:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 1 1) (seg 2 1):=
  check_sound _ _ _ _ (([0,0,0,0,0,10,30,30,30,30,30,30,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_2:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 1 2) (seg 2 2):=
  check_sound _ _ _ _ (([0,10,30,30,20,0,10,30,20,0,0,0,0,10,30,20,0,10,30,30,20,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_3:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 1 3) (seg 2 3):=
  check_sound _ _ _ _ (([10,30,30,30,30,30,30,20,0,0,0,0,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_4:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 1 4) (tailOut 1):=
  check_sound _ _ _ _ (([10,30,30,30,20,10,20,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step1 (k:Nat):CompleteStep (row 1 k) (row 2 k):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w1_0 (repeatWalk w1_1 k)) w1_2) (repeatWalk w1_3 k)) w1_4
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 2 0++copies (seg 2 1) k++seg 2 2++copies (seg 2 3) k++tailOut 1,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 1)
    decide +kernel
  · have ht:tailOut 1++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 1)).toList=seg 2 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 1)=center 2
    decide +kernel
theorem w2_0:Walk (initial 0) (⟨0,1,0,-1,true⟩ : State) (seg 2 0) (seg 3 0):=
  check_sound _ _ _ _ (([0,10,30,30,20,0,0,0,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w2_1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 2 1) (seg 3 1):=
  check_sound _ _ _ _ (([0,0,0,0,10,20,0,0,0,0,0,0,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w2_2:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 2 2) (seg 3 2):=
  check_sound _ _ _ _ (([0,0,10,20,10,30,20,0,10,20,0,0,10,20,0,10,30,20,10,20,0,0,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w2_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 2 3) (seg 3 3):=
  check_sound _ _ _ _ (([20,0,0,0,0,0,0,10,20,0,0,0,0,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w2_4:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 2 4) (tailOut 2):=
  check_sound _ _ _ _ (([20,0,0,0,10,30,30,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step2 (k:Nat):CompleteStep (row 2 k) (row 3 k):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w2_0 (repeatWalk w2_1 k)) w2_2) (repeatWalk w2_3 k)) w2_4
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 3 0++copies (seg 3 1) k++seg 3 2++copies (seg 3 3) k++tailOut 2,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 2)
    decide +kernel
  · have ht:tailOut 2++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 2)).toList=seg 3 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 2)=center 3
    decide +kernel
theorem w3_0:Walk (initial 0) (⟨0,1,1,-1,true⟩ : State) (seg 3 0) (seg 4 0):=
  check_sound _ _ _ _ (([0,10,30,20,0,10,30,20,10,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_1:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (seg 3 1) (seg 4 1):=
  check_sound _ _ _ _ (([30,20,10,30,30,20,10,30,20,10,30,20,10,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_2:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (seg 3 2) (seg 4 2):=
  check_sound _ _ _ _ (([30,20,10,30,20,0,10,30,20,0,0,0,0,10,30,20,0,10,30,20,10,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_3:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (seg 3 3) (seg 4 3):=
  check_sound _ _ _ _ (([20,10,30,20,10,30,20,10,30,30,20,10,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_4:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 3 4) (tailOut 3):=
  check_sound _ _ _ _ (([20,10,30,20,0,10,30,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step3 (k:Nat):CompleteStep (row 3 k) (row 4 k):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w3_0 (repeatWalk w3_1 k)) w3_2) (repeatWalk w3_3 k)) w3_4
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 4 0++copies (seg 4 1) k++seg 4 2++copies (seg 4 3) k++tailOut 3,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 3)
    decide +kernel
  · have ht:tailOut 3++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 3)).toList=seg 4 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 3)=center 4
    decide +kernel
theorem w4_0:Walk (initial 0) (⟨0,0,0,-1,true⟩ : State) (seg 4 0) (seg 5 0):=
  check_sound _ _ _ _ (([10,20,0,0,10,30,20,0,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_1:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 4 1) (seg 5 1):=
  check_sound _ _ _ _ (([0,10,20,0,0,0,0,10,30,30,20,0,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_2:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 4 2) (seg 5 2):=
  check_sound _ _ _ _ (([0,0,0,10,30,20,10,20,0,10,20,10,20,0,10,20,10,30,20,0,0,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_3:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 4 3) (seg 5 3):=
  check_sound _ _ _ _ (([0,0,10,30,30,20,0,0,0,0,10,20,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_4:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (seg 4 4) (tailOut 4):=
  check_sound _ _ _ _ (([0,0,10,30,20,0,0,10,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem step4 (k:Nat):CompleteStep (row 4 k) (row 5 k):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w4_0 (repeatWalk w4_1 k)) w4_2) (repeatWalk w4_3 k)) w4_4
  refine ⟨0,(⟨0,1,1,-1,true⟩ : State),seg 5 0++copies (seg 5 1) k++seg 5 2++copies (seg 5 3) k++tailOut 4,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,1,1,-1,true⟩ : State) (center 4)
    decide +kernel
  · have ht:tailOut 4++(terminalExtra (⟨0,1,1,-1,true⟩ : State) (center 4)).toList=seg 5 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,1,1,-1,true⟩ : State) (center 4)=center 5
    decide +kernel
theorem w5_0:Walk (initial 1) (⟨1,0,1,3,true⟩ : State) (seg 5 0) (seg 6 0):=
  check_sound _ _ _ _ (([27,2,7,2,18,21,18,32,26,13]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_1:Walk (⟨1,0,1,3,true⟩ : State) (⟨1,0,1,3,true⟩ : State) (seg 5 1) (seg 6 1):=
  check_sound _ _ _ _ (([37,32,37,32,26,13,37,21,7,2,18,32,26,13]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_2:Walk (⟨1,0,1,3,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 5 2) (seg 6 2):=
  check_sound _ _ _ _ (([26,13,37,21,18,32,26,2,18,32,26,13,37,21,7,13,37,21,18,32,26,13,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_3:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 5 3) (seg 6 3):=
  check_sound _ _ _ _ (([13,37,21,7,2,18,32,26,13,37,32,37,32,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_4:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,0,1,4,true⟩ : State) (seg 5 4) (tailOut 5):=
  check_sound _ _ _ _ (([13,37,21,18,21,7,2,7,14]:List Nat).map (decode 1)) (by decide +kernel)
theorem step5 (k:Nat):CompleteStep (row 5 k) (row 6 k):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w5_0 (repeatWalk w5_1 k)) w5_2) (repeatWalk w5_3 k)) w5_4
  refine ⟨1,(⟨1,0,1,4,true⟩ : State),seg 6 0++copies (seg 6 1) k++seg 6 2++copies (seg 6 3) k++tailOut 5,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨1,0,1,4,true⟩ : State) (center 5)
    decide +kernel
  · have ht:tailOut 5++(terminalExtra (⟨1,0,1,4,true⟩ : State) (center 5)).toList=seg 6 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,0,1,4,true⟩ : State) (center 5)=center 6
    decide +kernel
theorem w6_0:Walk (initial 0) (⟨0,1,1,-1,true⟩ : State) (seg 6 0) (seg 7 0):=
  check_sound _ _ _ _ (([10,30,30,30,30,30,30,30,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_1:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (seg 6 1) (seg 7 1):=
  check_sound _ _ _ _ (([30,30,30,30,30,30,30,30,30,30,30,30,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_2:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (seg 6 2) (seg 7 2):=
  check_sound _ _ _ _ (([30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_3:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (seg 6 3) (seg 7 3):=
  check_sound _ _ _ _ (([30,30,30,30,30,30,30,30,30,30,30,30,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_4:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 6 4) (tailOut 6):=
  check_sound _ _ _ _ (([30,30,30,30,30,30,30,30,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step6 (k:Nat):CompleteStep (row 6 k) (row 7 k):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w6_0 (repeatWalk w6_1 k)) w6_2) (repeatWalk w6_3 k)) w6_4
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 7 0++copies (seg 7 1) k++seg 7 2++copies (seg 7 3) k++tailOut 6,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 6)
    decide +kernel
  · have ht:tailOut 6++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 6)).toList=seg 7 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 6)=center 7
    decide +kernel
theorem safe0 (k:Nat):∃q,q∈(row 0 k).pairs∧9<q∧q≠11:=by
  have h:10∈seg 0 0:=by decide +kernel
  refine ⟨10,?_,by decide,by decide⟩
  simp only [row,List.mem_append,List.append_assoc]
  exact Or.inl h
theorem safe1 (k:Nat):∃q,q∈(row 1 k).pairs∧9<q∧q≠11:=by
  have h:17∈seg 1 0:=by decide +kernel
  refine ⟨17,?_,by decide,by decide⟩
  simp only [row,List.mem_append,List.append_assoc]
  exact Or.inl h
theorem safe2 (k:Nat):∃q,q∈(row 2 k).pairs∧9<q∧q≠11:=by
  have h:15∈seg 2 0:=by decide +kernel
  refine ⟨15,?_,by decide,by decide⟩
  simp only [row,List.mem_append,List.append_assoc]
  exact Or.inl h
theorem safe3 (k:Nat):∃q,q∈(row 3 k).pairs∧9<q∧q≠11:=by
  have h:10∈seg 3 0:=by decide +kernel
  refine ⟨10,?_,by decide,by decide⟩
  simp only [row,List.mem_append,List.append_assoc]
  exact Or.inl h
theorem safe4 (k:Nat):∃q,q∈(row 4 k).pairs∧9<q∧q≠11:=by
  have h:15∈seg 4 0:=by decide +kernel
  refine ⟨15,?_,by decide,by decide⟩
  simp only [row,List.mem_append,List.append_assoc]
  exact Or.inl h
theorem safe5 (k:Nat):∃q,q∈(row 5 k).pairs∧9<q∧q≠11:=by
  have h:17∈seg 5 0:=by decide +kernel
  refine ⟨17,?_,by decide,by decide⟩
  simp only [row,List.mem_append,List.append_assoc]
  exact Or.inl h
theorem safe6 (k:Nat):∃q,q∈(row 6 k).pairs∧9<q∧q≠11:=by
  have h:10∈seg 6 0:=by decide +kernel
  refine ⟨10,?_,by decide,by decide⟩
  simp only [row,List.mem_append,List.append_assoc]
  exact Or.inl h
theorem safe7 (k:Nat):∃q,q∈(row 7 k).pairs∧9<q∧q≠11:=by
  have h:17∈seg 7 0:=by decide +kernel
  refine ⟨17,?_,by decide,by decide⟩
  simp only [row,List.mem_append,List.append_assoc]
  exact Or.inl h

def P:List Nat:=[10,0,7,9,14,6,7,5,5,2]
def L:List Nat:=[1,2,0,3,0,7,3,9,4,6,7,5,5,2]
def S:List Nat:=[1,1,9,8,5,1,4,9,3,2,0]
def sourceHalf (k:Nat):List Nat:=P++copies L k++S
theorem rotatedCopies (x:Nat) (u:List Nat) (k:Nat):
    copies (x::u) k++[x]=[x]++copies (u++[x]) k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [copies,List.append_assoc,ih,List.cons_append,List.nil_append]
theorem sourceShape (k:Nat):
    row 0 k=⟨(sourceHalf k)++S.reverse++copies L.reverse k++P.reverse,none⟩:=by
  change (⟨P++copies L k++(S++S.reverse++[2])++copies ([5,5,7,6,4,9,3,7,0,3,0,2,1]++[2]) k++[5,5,7,6,14,9,7,0,10],none⟩:Word)=_
  have h:=rotatedCopies 2 [5,5,7,6,4,9,3,7,0,3,0,2,1] k
  simp only [sourceHalf,List.append_assoc]
  have hL:L.reverse=2::[5,5,7,6,4,9,3,7,0,3,0,2,1]:=by decide +kernel
  have hP:P.reverse=[2,5,5,7,6,14,9,7,0,10]:=by decide +kernel
  rw [hL,hP]
  simp only [show (2::[5,5,7,6,4,9,3,7,0,3,0,2,1])=[2]++[5,5,7,6,4,9,3,7,0,3,0,2,1] by rfl]
  have h2:=congrArg (fun xs:List Nat=>xs++[5,5,7,6,14,9,7,0,10]) h.symm
  simp only [List.append_assoc] at h2
  rw [h2]
  rfl
theorem copiesZeros (k:Nat):
    copies (List.replicate 14 0) k=List.replicate (14*k) 0:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [copies,ih,←repSum];congr 1;omega
theorem targetShape (k:Nat):
    row 7 k=⟨[17,1]++List.replicate (39+28*k) 0++[1,17],none⟩:=by
  change (⟨([17,1]++List.replicate 8 0)++copies (List.replicate 14 0) k++List.replicate 23 0++copies (List.replicate 14 0) k++(List.replicate 8 0++[1,17]),none⟩:Word)=_
  simp only [copiesZeros,←List.append_assoc]
  simp only [List.append_assoc,Fusion196.SingletonRelay.repJoin]
  rw [show 8+14*k+23+14*k+8=39+28*k by omega] <;> rfl
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms step4
#print axioms step5
#print axioms step6
#print axioms safe0
#print axioms safe1
#print axioms safe2
#print axioms safe3
#print axioms safe4
#print axioms safe5
#print axioms safe6
#print axioms safe7
#print axioms sourceShape
#print axioms targetShape
end Fusion196.DelayedDuplicatePump
