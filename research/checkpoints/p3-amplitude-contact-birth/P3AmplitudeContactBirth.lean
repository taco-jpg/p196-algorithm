import SingletonRelay
namespace Fusion196.P3AmplitudeContactBirth
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def seg (t i:Nat):List Nat:=((([[[15,11,10,8,9,10,8,9],[10,8,9],[10,8,9,10,8,9,12,6,9,10,8,9],[10,8,9],[10,8,9,10,8,9,10,8,9]],[[6,8,3,9,18,0,9,18],[0,9,18],[0,9,18,0,9,18,2,9,16,0,9,18],[0,9,18],[0,9,18,0,9,18,0,9,18,0]],[[12,16,7,9,16,2,9,16],[2,9,16],[2,9,16,2,9,16,6,9,12,2,9,16],[2,9,16],[2,9,16,2,9,16,2,9,16,1]],[[3,10,14,17,6,9,12,6],[9,12,6],[9,12,6,9,12,6,13,16,2,5,12,6],[9,12,6],[9,12,6,9,12,6,9,12,6,8]],[[7,1,10,15,14,9,4,14],[9,4,14],[9,4,14,9,4,14,7,13,5,11,4,14],[9,4,14],[9,4,14,9,4,14,9,4,13,16]],[[14,3,1,12,9,9,10,8],[9,10,8],[9,10,8,9,10,8,16,6,12,2,10,8],[9,10,8],[9,10,8,9,10,8,9,10,7,13]],[[5,8,4,4,3,0,1,9],[18,0,9],[18,0,9,18,0,9,15,13,9,5,3,9],[18,0,9],[18,0,9,18,0,9,18,0,8,11,5]],[[10,16,8,8,6,0,3,9],[16,2,9],[16,2,9,16,2,9,11,7,9,11,7,9],[16,2,9],[16,2,9,16,2,9,16,1,17,2,11]]]:List (List (List Nat))).getD t []).getD i [])
def center (t:Nat):Option Nat:=([some 10,none,none,some 2,some 4,some 10,none,none]:List (Option Nat)).getD t none
def row (t u v:Nat):Word:=⟨seg t 0++copies (seg t 1) u++seg t 2++copies (seg t 3) v++seg t 4,center t⟩
def tailOut (t:Nat):List Nat:=([[0,9,18,0,9,18,0,9,18],[2,9,16,2,9,16,2,9,16,1],[9,12,6,9,12,6,9,12,6,8],[9,4,14,9,4,14,9,4,13,16],[9,10,8,9,10,8,9,10,7,13],[18,0,9,18,0,9,18,0,8,11],[16,2,9,16,2,9,16,1,17,2,11]]:List (List Nat)).getD t []
theorem w0_0:Walk (initial 1) (⟨1,0,1,0,true⟩ : State) (seg 0 0) (seg 1 0):=
  check_sound _ _ _ _ (([36,32,20,19,10,20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_1:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 1) (seg 1 1):=
  check_sound _ _ _ _ (([20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_2:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 2) (seg 1 2):=
  check_sound _ _ _ _ (([20,19,10,20,19,10,22,17,10,20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_3:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 3) (seg 1 3):=
  check_sound _ _ _ _ (([20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem w0_4:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (seg 0 4) (tailOut 0):=
  check_sound _ _ _ _ (([20,19,10,20,19,10,20,19,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem step0 (u v:Nat):CompleteStep (row 0 u v) (row 1 u v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w0_0 (repeatWalk w0_1 u)) w0_2) (repeatWalk w0_3 v)) w0_4
  refine ⟨1,(⟨1,0,1,0,true⟩ : State),seg 1 0++copies (seg 1 1) u++seg 1 2++copies (seg 1 3) v++tailOut 0,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨1,0,1,0,true⟩ : State) (center 0)
    decide +kernel
  · have ht:tailOut 0++(terminalExtra (⟨1,0,1,0,true⟩ : State) (center 0)).toList=seg 1 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,0,1,0,true⟩ : State) (center 0)=center 1
    decide +kernel
theorem w1_0:Walk (initial 0) (⟨0,1,0,-1,true⟩ : State) (seg 1 0) (seg 2 0):=
  check_sound _ _ _ _ (([0,0,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 1 1) (seg 2 1):=
  check_sound _ _ _ _ (([10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_2:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 1 2) (seg 2 2):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_3:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 1 3) (seg 2 3):=
  check_sound _ _ _ _ (([10,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w1_4:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 1 4) (tailOut 1):=
  check_sound _ _ _ _ (([10,10,20,10,10,20,10,10,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step1 (u v:Nat):CompleteStep (row 1 u v) (row 2 u v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w1_0 (repeatWalk w1_1 u)) w1_2) (repeatWalk w1_3 v)) w1_4
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 2 0++copies (seg 2 1) u++seg 2 2++copies (seg 2 3) v++tailOut 1,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 1)
    decide +kernel
  · have ht:tailOut 1++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 1)).toList=seg 2 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 1)=center 2
    decide +kernel
theorem w2_0:Walk (initial 1) (⟨1,1,0,6,true⟩ : State) (seg 2 0) (seg 3 0):=
  check_sound _ _ _ _ (([33,26,18,10,26,13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_1:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 2 1) (seg 3 1):=
  check_sound _ _ _ _ (([13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_2:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 2 2) (seg 3 2):=
  check_sound _ _ _ _ (([13,10,26,13,10,26,17,10,22,13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_3:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,1,0,6,true⟩ : State) (seg 2 3) (seg 3 3):=
  check_sound _ _ _ _ (([13,10,26]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2_4:Walk (⟨1,1,0,6,true⟩ : State) (⟨1,0,0,1,true⟩ : State) (seg 2 4) (tailOut 2):=
  check_sound _ _ _ _ (([13,10,26,13,10,26,13,10,26,1]:List Nat).map (decode 1)) (by decide +kernel)
theorem step2 (u v:Nat):CompleteStep (row 2 u v) (row 3 u v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w2_0 (repeatWalk w2_1 u)) w2_2) (repeatWalk w2_3 v)) w2_4
  refine ⟨1,(⟨1,0,0,1,true⟩ : State),seg 3 0++copies (seg 3 1) u++seg 3 2++copies (seg 3 3) v++tailOut 2,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨1,0,0,1,true⟩ : State) (center 2)
    decide +kernel
  · have ht:tailOut 2++(terminalExtra (⟨1,0,0,1,true⟩ : State) (center 2)).toList=seg 3 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,0,0,1,true⟩ : State) (center 2)=center 3
    decide +kernel
theorem w3_0:Walk (initial 0) (⟨0,0,1,-1,true⟩ : State) (seg 3 0) (seg 4 0):=
  check_sound _ _ _ _ (([10,30,30,20,10,10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_1:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 3 1) (seg 4 1):=
  check_sound _ _ _ _ (([10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_2:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 3 2) (seg 4 2):=
  check_sound _ _ _ _ (([10,20,10,10,20,10,30,20,0,10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 3 3) (seg 4 3):=
  check_sound _ _ _ _ (([10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w3_4:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 3 4) (tailOut 3):=
  check_sound _ _ _ _ (([10,20,10,10,20,10,10,20,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step3 (u v:Nat):CompleteStep (row 3 u v) (row 4 u v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w3_0 (repeatWalk w3_1 u)) w3_2) (repeatWalk w3_3 v)) w3_4
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 4 0++copies (seg 4 1) u++seg 4 2++copies (seg 4 3) v++tailOut 3,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 3)
    decide +kernel
  · have ht:tailOut 3++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 3)).toList=seg 4 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 3)=center 4
    decide +kernel
theorem w4_0:Walk (initial 0) (⟨0,1,0,-1,true⟩ : State) (seg 4 0) (seg 5 0):=
  check_sound _ _ _ _ (([0,10,30,30,20,20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 1) (seg 5 1):=
  check_sound _ _ _ _ (([20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_2:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 2) (seg 5 2):=
  check_sound _ _ _ _ (([20,10,20,20,10,20,10,20,10,20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_3:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 3) (seg 5 3):=
  check_sound _ _ _ _ (([20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem w4_4:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (seg 4 4) (tailOut 4):=
  check_sound _ _ _ _ (([20,10,20,20,10,20,20,10,30,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem step4 (u v:Nat):CompleteStep (row 4 u v) (row 5 u v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w4_0 (repeatWalk w4_1 u)) w4_2) (repeatWalk w4_3 v)) w4_4
  refine ⟨0,(⟨0,1,0,-1,true⟩ : State),seg 5 0++copies (seg 5 1) u++seg 5 2++copies (seg 5 3) v++tailOut 4,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,1,0,-1,true⟩ : State) (center 4)
    decide +kernel
  · have ht:tailOut 4++(terminalExtra (⟨0,1,0,-1,true⟩ : State) (center 4)).toList=seg 5 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,1,0,-1,true⟩ : State) (center 4)=center 5
    decide +kernel
theorem w5_0:Walk (initial 1) (⟨1,0,1,9,true⟩ : State) (seg 5 0) (seg 6 0):=
  check_sound _ _ _ _ (([24,3,12,33,30,30,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_1:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,0,1,9,true⟩ : State) (seg 5 1) (seg 6 1):=
  check_sound _ _ _ _ (([10,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_2:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,0,1,9,true⟩ : State) (seg 5 2) (seg 6 2):=
  check_sound _ _ _ _ (([10,20,19,10,20,19,26,17,22,13,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_3:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,0,1,9,true⟩ : State) (seg 5 3) (seg 6 3):=
  check_sound _ _ _ _ (([10,20,19]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5_4:Walk (⟨1,0,1,9,true⟩ : State) (⟨1,1,1,4,true⟩ : State) (seg 5 4) (tailOut 5):=
  check_sound _ _ _ _ (([10,20,19,10,20,19,10,20,18,34]:List Nat).map (decode 1)) (by decide +kernel)
theorem step5 (u v:Nat):CompleteStep (row 5 u v) (row 6 u v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w5_0 (repeatWalk w5_1 u)) w5_2) (repeatWalk w5_3 v)) w5_4
  refine ⟨1,(⟨1,1,1,4,true⟩ : State),seg 6 0++copies (seg 6 1) u++seg 6 2++copies (seg 6 3) v++tailOut 5,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨1,1,1,4,true⟩ : State) (center 5)
    decide +kernel
  · have ht:tailOut 5++(terminalExtra (⟨1,1,1,4,true⟩ : State) (center 5)).toList=seg 6 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨1,1,1,4,true⟩ : State) (center 5)=center 6
    decide +kernel
theorem w6_0:Walk (initial 0) (⟨0,0,1,-1,true⟩ : State) (seg 6 0) (seg 7 0):=
  check_sound _ _ _ _ (([0,0,0,0,0,0,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_1:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 6 1) (seg 7 1):=
  check_sound _ _ _ _ (([20,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_2:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 6 2) (seg 7 2):=
  check_sound _ _ _ _ (([20,10,10,20,10,10,30,20,20,0,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (seg 6 3) (seg 7 3):=
  check_sound _ _ _ _ (([20,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem w6_4:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (seg 6 4) (tailOut 6):=
  check_sound _ _ _ _ (([20,10,10,20,10,10,20,0,10,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step6 (u v:Nat):CompleteStep (row 6 u v) (row 7 u v):=by
  have h:=appendWalk (appendWalk (appendWalk (appendWalk w6_0 (repeatWalk w6_1 u)) w6_2) (repeatWalk w6_3 v)) w6_4
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),seg 7 0++copies (seg 7 1) u++seg 7 2++copies (seg 7 3) v++tailOut 6,by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 6)
    decide +kernel
  · have ht:tailOut 6++(terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 6)).toList=seg 7 4:=by decide +kernel
    simp only [row,List.append_assoc]
    rw [ht]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 6)=center 7
    decide +kernel
theorem source_shape (u v:Nat):
 (row 0 u v).pairs=[15,11,10,8,9,10,8,9]++copies [10,8,9] u++[10,8,9,10,8,9,12,6,9,10,8,9]++copies [10,8,9] v++[10,8,9,10,8,9,10,8,9]:=rfl
theorem target_shape (u v:Nat):
 (row 7 u v).pairs=[10,16,8,8,6,0,3,9]++copies [16,2,9] u++[16,2,9,16,2,9,11,7,9,11,7,9]++copies [16,2,9] v++[16,2,9,16,2,9,16,1,17,2,11]:=rfl
theorem safe_row (t u v:Nat) (ht:t<8):
 ∃x:Nat,x∈(row t u v).pairs∧9<x∧x≠11:=by
  have hh:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7:=by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    have h:18∈seg 6 2:=by decide +kernel
    simp only [row,List.mem_append,h,true_or,or_true]
  · refine ⟨10,?_,by decide,by decide⟩
    have h:10∈seg 7 0:=by decide +kernel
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
end Fusion196.P3AmplitudeContactBirth
