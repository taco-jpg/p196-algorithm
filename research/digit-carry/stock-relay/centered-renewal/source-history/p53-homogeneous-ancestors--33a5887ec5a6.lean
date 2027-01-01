import SingletonRelay
namespace Fusion196.Recovery962P53HomogeneousAncestors
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repSum)
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def fixed (t i:Nat):List Nat:=((([[[10,4,6,4,1,7,9,11,2,9,0,9,6,9,17,4,0,3,0,2,1,1,3,4,2,7,0,0,15,9,0,7,9,15,7,4,6,3,6,9,2,3,2,9,3,9,7,8,8,7,8,16,9],[9,9,9,9,2,1,2,1,1,2,0,6,0,7,6,7,0,3,6,3,5,2,3,9,11,18,9,3,9,9,2,7,5,6,8,8,7,9,6,9,5,1,9,12,0,9,0,7,7,9,11,8,5,3,5,8,9,9],[9,9,9,8,5,3,5,8,11,9,7,7,0,9,0,12,9,1,5,9,6,9,7,8,8,6,5,7,2,9,9,3,9,18,11,9,3,2,5,3,6,3,0,7,6,7,0,6,0,2,1,1,2,1,2,9,14,9],[4,9,14,2,14,9,3,5,6,4,1,7,9,11,2,9,0,9,6,9,17,4,0,3,0,2,1,1,3,4,2,7,0,0,15,9,0,7,9,15,7,4,6,3,6,9,2,3,2,9,3,9,5,1,1,5,15,9],[9,9,2,1,2,1,1,2,0,6,0,7,6,7,0,3,6,3,5,2,3,9,11,18,9,3,9,9,2,7,5,6,8,8,7,9,6,9,5,1,9,12,0,9,0,7,7,9,11,8,5,3,4,15,9,9],[9,9,9,9,4]],[[1,5,10,10,5,8,17,1,4,11,9,9,15,16,7,12,4,3,3,2,3,2,4,7,6,9,7,0,6,5,10,7,17,5,13,11,10,9,9,15,11,5,5,11,12,12,16,15,16,15,15,15,6],[9,9,9,9,12,3,3,3,2,3,2,6,6,7,13,13,7,3,9,9,8,7,5,13,1,11,8,13,12,18,11,9,12,11,14,16,15,16,15,15,14,6,11,2,3,9,9,7,14,17,1,10,13,8,8,13,17,18],[18,18,18,17,13,8,8,13,10,1,17,14,7,9,9,3,2,11,6,14,15,15,16,15,16,14,11,12,9,11,18,12,13,8,11,1,13,5,7,8,9,9,3,7,13,13,7,6,6,2,3,2,3,3,3,12,4,4],[14,14,4,7,7,4,13,8,11,10,5,8,17,1,4,11,9,9,15,16,7,12,4,3,3,2,3,2,4,7,6,9,7,0,6,5,10,7,17,5,13,11,10,9,9,15,11,5,5,11,12,12,14,6,2,6,11,5],[9,9,12,3,3,3,2,3,2,6,6,7,13,13,7,3,9,9,8,7,5,13,1,11,8,13,12,18,11,9,12,11,14,16,15,16,15,15,14,6,11,2,3,9,9,7,14,17,1,10,13,8,7,10,5,9],[9,9,9,9,14,11]],[[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14],[9,9,9,9,4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16,18],[18,18,18,16,7,17,17,7,1,4,15,9,15,18,18,6,5,2,14,9,12,12,14,12,14,10,4,6,0,4,18,6,7,18,2,4,6,11,14,16,18,18,6,15,7,7,15,12,12,4,6,4,6,6,7,4,9,9],[9,9,9,14,14,9,6,18,3,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,9,13,4,13,2,12],[9,9,4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,15,0,12,9],[9,9,9,9,9,4]],[[5,2,3,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4,9],[9,9,9,9,9,14,12,12,8,12,9,5,6,11,15,15,10,14,17,18,14,10,3,13,8,5,16,15,13,16,9,0,12,9,1,10,6,10,6,6,0,9,5,10,13,17,18,12,0,11,9,2,15,15,15,16,13,18],[18,18,18,13,16,15,15,15,2,9,11,0,12,18,17,13,10,5,9,0,6,6,10,6,10,1,9,12,0,9,16,13,15,16,5,8,13,3,10,14,18,17,14,10,15,15,11,6,5,9,12,8,12,12,14,9,9,9],[9,9,9,9,9,9,14,16,7,3,3,16,9,7,18,6,0,1,5,8,13,9,18,12,12,8,12,8,17,9,6,18,9,2,5,3,2,13,10,5,15,8,4,0,1,4,8,3,3,7,12,13,9,6,10,6,6,4],[9,9,9,14,12,12,8,12,9,5,6,11,15,15,10,14,17,18,14,10,3,13,8,5,16,15,13,16,9,0,12,9,1,10,6,10,6,6,0,9,5,10,13,17,18,12,0,11,9,2,15,15,11,2,4,9],[9,9,9,9,9,9]],[[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9],[9,9,9,9,9,9,6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8,18],[18,18,18,8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10,0,0,0],[0,0,0,0,0,0,10,13,15,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9],[9,9,9,9,6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,3,5,8,18],[18,18,18,18,18,18]],[[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2,9],[9,9,9,9,9,9,16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17],[18,18,18,17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,7,1,0,0],[0,0,0,0,0,0,1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2],[9,9,9,9,16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17],[18,18,18,18,18,18]]] : List (List (List Nat))).getD t []).getD i [])
def tile (t i:Nat):List Nat:=((([[[9],[9],[9],[9],[9]],[[9],[18],[9],[9],[9]],[[9],[18],[9],[9],[9]],[[9],[18],[9],[9],[9]],[[9],[18],[0],[9],[18]],[[9],[18],[0],[9],[18]]] : List (List (List Nat))).getD t []).getD i [])
def center (t:Nat):Option Nat:=([some 16,none,none,none,none,some 18]:List (Option Nat)).getD t none
def rowPairs (t u v w z k:Nat):List Nat:=fixed t 0++copies (tile t 0) (u+1)++fixed t 1++copies (tile t 1) (v+1)++fixed t 2++copies (tile t 2) (w+1)++fixed t 3++copies (tile t 3) (z+1)++fixed t 4++copies (tile t 4) (k+1)++fixed t 5
def row (t u v w z k:Nat):Word:=⟨rowPairs t u v w z k,center t⟩
theorem p0_0:Walk (initial 1) (⟨1,1,0,9,true⟩ : State) (fixed 0 0) (fixed 1 0):=
  check_sound _ _ _ _ (([20,4,6,4,1,18,10,21,2,9,0,9,17,10,27,4,0,3,0,2,1,1,3,4,2,7,0,11,25,29,0,18,10,25,7,4,6,3,6,9,2,3,2,9,3,9,7,8,8,7,19,26,29]:List Nat).map (decode 1)) (by decide +kernel)
theorem l0_0:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (tile 0 0) (tile 1 0):=
  check_sound _ _ _ _ (([29]:List Nat).map (decode 1)) (by decide +kernel)
theorem p0_1:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,0,0,9,true⟩ : State) (fixed 0 1) (fixed 1 1):=
  check_sound _ _ _ _ (([29,29,29,29,2,1,2,1,1,2,0,6,0,7,6,7,0,3,6,3,5,2,14,10,32,28,29,3,9,9,2,7,5,6,8,8,7,9,6,9,5,12,10,22,0,9,0,7,18,10,21,8,5,3,5,8,9,9]:List Nat).map (decode 1)) (by decide +kernel)
theorem l0_1:Walk (⟨1,0,0,9,true⟩ : State) (⟨1,0,0,9,true⟩ : State) (tile 0 1) (tile 1 1):=
  check_sound _ _ _ _ (([9]:List Nat).map (decode 1)) (by decide +kernel)
theorem p0_2:Walk (⟨1,0,0,9,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (fixed 0 2) (fixed 1 2):=
  check_sound _ _ _ _ (([9,9,9,8,5,3,5,19,21,29,7,7,0,9,11,22,29,1,5,9,6,9,7,8,8,6,5,7,2,9,9,14,10,39,21,29,3,2,5,3,6,3,0,7,6,7,0,6,0,2,1,1,2,1,13,10,24,29]:List Nat).map (decode 1)) (by decide +kernel)
theorem l0_2:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (tile 0 2) (tile 1 2):=
  check_sound _ _ _ _ (([29]:List Nat).map (decode 1)) (by decide +kernel)
theorem p0_3:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (fixed 0 3) (fixed 1 3):=
  check_sound _ _ _ _ (([15,10,24,13,24,29,3,5,6,4,1,18,10,21,2,9,0,9,17,10,27,4,0,3,0,2,1,1,3,4,2,7,0,11,25,29,0,18,10,25,7,4,6,3,6,9,2,3,2,9,3,9,5,1,1,16,25,29]:List Nat).map (decode 1)) (by decide +kernel)
theorem l0_3:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (tile 0 3) (tile 1 3):=
  check_sound _ _ _ _ (([29]:List Nat).map (decode 1)) (by decide +kernel)
theorem p0_4:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (fixed 0 4) (fixed 1 4):=
  check_sound _ _ _ _ (([29,29,2,1,2,1,1,2,0,6,0,7,6,7,0,3,6,3,5,2,14,10,32,28,29,3,9,9,2,7,5,6,8,8,7,9,6,9,5,12,10,22,0,9,0,7,18,10,21,8,5,3,15,25,29,29]:List Nat).map (decode 1)) (by decide +kernel)
theorem l0_4:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (tile 0 4) (tile 1 4):=
  check_sound _ _ _ _ (([29]:List Nat).map (decode 1)) (by decide +kernel)
theorem p0_5:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,0,1,5,true⟩ : State) (fixed 0 5) ([9,9,9,9,14]):=
  check_sound _ _ _ _ (([29,29,29,29,15]:List Nat).map (decode 1)) (by decide +kernel)
theorem step0 (u v w z k:Nat):CompleteStep (row 0 u v w z k) (row 1 u v w z k):=by
  have h:=(appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk p0_0 (repeatWalk l0_0 (u+1))) p0_1) (repeatWalk l0_1 (v+1))) p0_2) (repeatWalk l0_2 (w+1))) p0_3) (repeatWalk l0_3 (z+1))) p0_4) (repeatWalk l0_4 (k+1))) p0_5)
  refine ⟨1,(⟨1,0,1,5,true⟩ : State),(fixed 1 0++copies (tile 1 0) (u+1)++fixed 1 1++copies (tile 1 1) (v+1)++fixed 1 2++copies (tile 1 2) (w+1)++fixed 1 3++copies (tile 1 3) (z+1)++fixed 1 4++copies (tile 1 4) (k+1)++[9,9,9,9,14]),by decide,?_,?_,?_,?_⟩
  · simpa only [row,rowPairs,List.append_assoc] using h
  · change Terminal (⟨1,0,1,5,true⟩ : State) (center 0)
    decide +kernel
  · simp only [row,rowPairs,List.append_assoc]
    rfl
  · change terminalCenter (⟨1,0,1,5,true⟩ : State) (center 0)=center 1
    decide +kernel
theorem p1_0:Walk (initial 0) (⟨0,0,1,-1,true⟩ : State) (fixed 1 0) (fixed 2 0):=
  check_sound _ _ _ _ (([0,10,30,20,0,10,20,0,10,30,30,30,30,20,10,20,0,0,0,0,0,0,0,0,0,0,0,0,0,10,20,10,20,10,30,30,30,30,30,30,20,0,10,30,30,30,30,30,30,30,30,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem l1_0:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (tile 1 0) (tile 2 0):=
  check_sound _ _ _ _ (([10]:List Nat).map (decode 0)) (by decide +kernel)
theorem p1_1:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (fixed 1 1) (fixed 2 1):=
  check_sound _ _ _ _ (([10,10,10,10,20,0,0,0,0,0,0,0,0,10,30,20,0,0,0,0,0,0,10,20,10,20,10,30,30,30,30,30,30,30,30,30,30,30,30,30,20,10,20,0,0,0,0,10,30,20,10,30,20,0,10,30,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem l1_1:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (tile 1 1) (tile 2 1):=
  check_sound _ _ _ _ (([30]:List Nat).map (decode 0)) (by decide +kernel)
theorem p1_2:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (fixed 1 2) (fixed 2 2):=
  check_sound _ _ _ _ (([30,30,30,30,20,0,10,30,20,10,30,20,0,0,0,0,10,20,10,30,30,30,30,30,30,30,30,30,30,30,30,30,20,10,20,10,20,0,0,0,0,0,0,10,30,20,0,0,0,0,0,0,0,0,10,20,0,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem l1_2:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (tile 1 2) (tile 2 2):=
  check_sound _ _ _ _ (([10]:List Nat).map (decode 0)) (by decide +kernel)
theorem p1_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (fixed 1 3) (fixed 2 3):=
  check_sound _ _ _ _ (([30,20,0,0,0,10,20,10,30,20,0,10,20,0,10,30,30,30,30,20,10,20,0,0,0,0,0,0,0,0,0,0,0,0,0,10,20,10,20,10,30,30,30,30,30,30,20,0,10,30,30,30,20,0,0,10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem l1_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (tile 1 3) (tile 2 3):=
  check_sound _ _ _ _ (([10]:List Nat).map (decode 0)) (by decide +kernel)
theorem p1_4:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (fixed 1 4) (fixed 2 4):=
  check_sound _ _ _ _ (([10,10,20,0,0,0,0,0,0,0,0,10,30,20,0,0,0,0,0,0,10,20,10,20,10,30,30,30,30,30,30,30,30,30,30,30,30,30,20,10,20,0,0,0,0,10,30,20,10,30,20,0,10,20,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem l1_4:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (tile 1 4) (tile 2 4):=
  check_sound _ _ _ _ (([10]:List Nat).map (decode 0)) (by decide +kernel)
theorem p1_5:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (fixed 1 5) (fixed 2 5):=
  check_sound _ _ _ _ (([10,10,10,10,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem step1 (u v w z k:Nat):CompleteStep (row 1 u v w z k) (row 2 u v w z k):=by
  have h:=(appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk p1_0 (repeatWalk l1_0 (u+1))) p1_1) (repeatWalk l1_1 (v+1))) p1_2) (repeatWalk l1_2 (w+1))) p1_3) (repeatWalk l1_3 (z+1))) p1_4) (repeatWalk l1_4 (k+1))) p1_5)
  refine ⟨0,(⟨0,1,1,-1,true⟩ : State),(rowPairs 2 u v w z k),by decide,?_,?_,?_,?_⟩
  · simpa only [row,rowPairs,List.append_assoc] using h
  · change Terminal (⟨0,1,1,-1,true⟩ : State) (center 1)
    decide +kernel
  · simp only [row,rowPairs,List.append_assoc]
    rw [show terminalExtra (⟨0,1,1,-1,true⟩ : State) (center 1)=none by rfl]
    simp only [Option.toList_none,List.append_nil]
  · change terminalCenter (⟨0,1,1,-1,true⟩ : State) (center 1)=center 2
    decide +kernel
theorem p2_0:Walk (initial 0) (⟨0,1,0,-1,true⟩ : State) (fixed 2 0) (fixed 3 0):=
  check_sound _ _ _ _ (([10,20,0,10,30,30,20,0,0,0,0,10,30,30,20,0,0,0,0,0,0,0,10,30,30,30,20,10,30,20,10,30,30,20,0,0,0,0,10,20,10,30,20,0,0,10,30,30,30,30,30,30,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem l2_0:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (tile 2 0) (tile 3 0):=
  check_sound _ _ _ _ (([20]:List Nat).map (decode 0)) (by decide +kernel)
theorem p2_1:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (fixed 2 1) (fixed 3 1):=
  check_sound _ _ _ _ (([20,20,20,20,0,0,0,0,0,0,10,30,30,20,0,10,20,10,30,30,30,30,20,0,0,10,20,0,10,20,0,0,0,10,30,30,30,30,30,30,30,20,0,0,10,30,30,30,30,20,0,0,10,30,20,10,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem l2_1:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (tile 2 1) (tile 3 1):=
  check_sound _ _ _ _ (([30]:List Nat).map (decode 0)) (by decide +kernel)
theorem p2_2:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (fixed 2 2) (fixed 3 2):=
  check_sound _ _ _ _ (([30,30,30,20,10,30,20,0,0,10,30,30,30,30,20,0,0,10,30,30,30,30,30,30,30,20,0,0,0,10,20,0,10,20,0,0,10,30,30,30,30,20,10,20,0,10,30,30,20,0,0,0,0,0,0,10,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem l2_2:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (tile 2 2) (tile 3 2):=
  check_sound _ _ _ _ (([10]:List Nat).map (decode 0)) (by decide +kernel)
theorem p2_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (fixed 2 3) (fixed 3 3):=
  check_sound _ _ _ _ (([10,10,10,30,20,20,10,20,0,10,30,30,20,0,0,0,0,10,30,30,20,0,0,0,0,0,0,0,10,30,30,30,20,10,30,20,10,30,30,20,0,0,0,0,10,20,10,30,20,0,0,10,10,20,10,20,10,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem l2_3:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (tile 2 3) (tile 3 3):=
  check_sound _ _ _ _ (([20]:List Nat).map (decode 0)) (by decide +kernel)
theorem p2_4:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (fixed 2 4) (fixed 3 4):=
  check_sound _ _ _ _ (([20,20,0,0,0,0,0,0,10,30,30,20,0,10,20,10,30,30,30,30,20,0,0,10,20,0,10,20,0,0,0,10,30,30,30,30,30,30,30,20,0,0,10,30,30,30,30,20,0,0,10,30,20,10,20,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem l2_4:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (tile 2 4) (tile 3 4):=
  check_sound _ _ _ _ (([20]:List Nat).map (decode 0)) (by decide +kernel)
theorem p2_5:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (fixed 2 5) (fixed 3 5):=
  check_sound _ _ _ _ (([20,20,20,20,20,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step2 (u v w z k:Nat):CompleteStep (row 2 u v w z k) (row 3 u v w z k):=by
  have h:=(appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk p2_0 (repeatWalk l2_0 (u+1))) p2_1) (repeatWalk l2_1 (v+1))) p2_2) (repeatWalk l2_2 (w+1))) p2_3) (repeatWalk l2_3 (z+1))) p2_4) (repeatWalk l2_4 (k+1))) p2_5)
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),(rowPairs 3 u v w z k),by decide,?_,?_,?_,?_⟩
  · simpa only [row,rowPairs,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 2)
    decide +kernel
  · simp only [row,rowPairs,List.append_assoc]
    rw [show terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 2)=none by rfl]
    simp only [Option.toList_none,List.append_nil]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 2)=center 3
    decide +kernel
theorem p3_0:Walk (initial 0) (⟨0,0,1,-1,true⟩ : State) (fixed 3 0) (fixed 4 0):=
  check_sound _ _ _ _ (([0,0,0,0,10,20,20,10,20,0,0,0,0,10,30,30,30,30,20,10,20,10,20,20,10,20,20,0,0,0,10,30,20,10,20,0,0,0,0,0,0,0,0,10,30,20,20,10,20,0,0,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem l3_0:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (tile 3 0) (tile 4 0):=
  check_sound _ _ _ _ (([10]:List Nat).map (decode 0)) (by decide +kernel)
theorem p3_1:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (fixed 3 1) (fixed 4 1):=
  check_sound _ _ _ _ (([10,10,10,10,10,30,30,20,10,20,20,0,10,30,30,30,30,30,30,30,30,20,10,20,0,10,30,30,30,20,20,10,20,20,10,20,10,20,0,0,0,0,10,30,30,30,30,20,10,20,20,10,30,30,30,30,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem l3_1:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (tile 3 1) (tile 4 1):=
  check_sound _ _ _ _ (([30]:List Nat).map (decode 0)) (by decide +kernel)
theorem p3_2:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (fixed 3 2) (fixed 4 2):=
  check_sound _ _ _ _ (([30,30,30,30,30,30,30,20,10,10,20,10,30,30,30,30,20,0,0,0,0,10,20,10,20,10,10,20,10,10,30,30,30,20,0,10,20,10,30,30,30,30,30,30,30,30,20,0,10,10,20,10,30,30,30,30,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem l3_2:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (tile 3 2) (tile 4 2):=
  check_sound _ _ _ _ (([30]:List Nat).map (decode 0)) (by decide +kernel)
theorem p3_3:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (fixed 3 3) (fixed 4 3):=
  check_sound _ _ _ _ (([30,30,30,30,30,30,30,20,0,0,10,20,20,10,20,0,0,0,0,10,30,30,30,30,20,10,20,10,20,20,10,20,20,0,0,0,10,30,20,10,20,0,0,0,0,0,0,0,0,10,30,20,20,10,20,0,0,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem l3_3:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) (tile 3 3) (tile 4 3):=
  check_sound _ _ _ _ (([10]:List Nat).map (decode 0)) (by decide +kernel)
theorem p3_4:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (fixed 3 4) (fixed 4 4):=
  check_sound _ _ _ _ (([10,10,10,30,30,20,10,20,20,0,10,30,30,30,30,30,30,30,30,20,10,20,0,10,30,30,30,20,20,10,20,20,10,20,10,20,0,0,0,0,10,30,30,30,30,20,10,20,20,10,30,30,20,0,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem l3_4:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (tile 3 4) (tile 4 4):=
  check_sound _ _ _ _ (([0]:List Nat).map (decode 0)) (by decide +kernel)
theorem p3_5:Walk (⟨0,0,0,-1,true⟩ : State) (⟨0,0,0,-1,true⟩ : State) (fixed 3 5) (fixed 4 5):=
  check_sound _ _ _ _ (([0,0,0,0,0,0]:List Nat).map (decode 0)) (by decide +kernel)
theorem step3 (u v w z k:Nat):CompleteStep (row 3 u v w z k) (row 4 u v w z k):=by
  have h:=(appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk p3_0 (repeatWalk l3_0 (u+1))) p3_1) (repeatWalk l3_1 (v+1))) p3_2) (repeatWalk l3_2 (w+1))) p3_3) (repeatWalk l3_3 (z+1))) p3_4) (repeatWalk l3_4 (k+1))) p3_5)
  refine ⟨0,(⟨0,0,0,-1,true⟩ : State),(rowPairs 4 u v w z k),by decide,?_,?_,?_,?_⟩
  · simpa only [row,rowPairs,List.append_assoc] using h
  · change Terminal (⟨0,0,0,-1,true⟩ : State) (center 3)
    decide +kernel
  · simp only [row,rowPairs,List.append_assoc]
    rw [show terminalExtra (⟨0,0,0,-1,true⟩ : State) (center 3)=none by rfl]
    simp only [Option.toList_none,List.append_nil]
  · change terminalCenter (⟨0,0,0,-1,true⟩ : State) (center 3)=center 4
    decide +kernel
theorem p4_0:Walk (initial 1) (⟨1,1,0,9,true⟩ : State) (fixed 4 0) (fixed 5 0):=
  check_sound _ _ _ _ (([20,4,6,6,18,33,30,37,37,23,0,13,31,27,7,11,28,6,16,28,15,39,35,30,35,26,29,16,20,6,5,7,12,33,31,27,8,0,2,19,26,6,17,25,5,18,10,24,11,34,22,29,29]:List Nat).map (decode 1)) (by decide +kernel)
theorem l4_0:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (tile 4 0) (tile 5 0):=
  check_sound _ _ _ _ (([29]:List Nat).map (decode 1)) (by decide +kernel)
theorem p4_1:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,1,9,true⟩ : State) (fixed 4 1) (fixed 5 1):=
  check_sound _ _ _ _ (([29,29,29,29,29,29,6,16,28,15,10,32,23,14,33,22,13,31,37,39,20,1,8,17,38,32,34,22,19,23,29,2,4,9,4,11,24,11,34,22,11,39,21,1,19,37,28,5,2,2,9,17,32,33,33,24,19,39]:List Nat).map (decode 1)) (by decide +kernel)
theorem l4_1:Walk (⟨1,1,1,9,true⟩ : State) (⟨1,1,1,9,true⟩ : State) (tile 4 1) (tile 5 1):=
  check_sound _ _ _ _ (([39]:List Nat).map (decode 1)) (by decide +kernel)
theorem p4_2:Walk (⟨1,1,1,9,true⟩ : State) (⟨1,0,0,0,true⟩ : State) (fixed 4 2) (fixed 5 2):=
  check_sound _ _ _ _ (([39,39,28,19,35,33,33,21,6,9,2,2,16,39,26,8,12,32,28,11,33,23,11,24,0,4,9,4,13,10,23,19,33,34,32,27,6,8,12,31,39,37,20,13,33,22,14,34,21,29,15,28,5,17,20,0,0,0]:List Nat).map (decode 1)) (by decide +kernel)
theorem l4_2:Walk (⟨1,0,0,0,true⟩ : State) (⟨1,0,0,0,true⟩ : State) (tile 4 2) (tile 5 2):=
  check_sound _ _ _ _ (([0]:List Nat).map (decode 1)) (by decide +kernel)
theorem p4_3:Walk (⟨1,0,0,0,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (fixed 4 3) (fixed 5 3):=
  check_sound _ _ _ _ (([0,0,0,0,0,11,31,34,25,6,18,33,30,37,37,23,0,13,31,27,7,11,28,6,16,28,15,39,35,30,35,26,29,16,20,6,5,7,12,33,31,27,8,0,2,19,26,6,17,25,5,18,10,24,11,34,22,29]:List Nat).map (decode 1)) (by decide +kernel)
theorem l4_3:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,0,9,true⟩ : State) (tile 4 3) (tile 5 3):=
  check_sound _ _ _ _ (([29]:List Nat).map (decode 1)) (by decide +kernel)
theorem p4_4:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,1,9,true⟩ : State) (fixed 4 4) (fixed 5 4):=
  check_sound _ _ _ _ (([29,29,29,29,6,16,28,15,10,32,23,14,33,22,13,31,37,39,20,1,8,17,38,32,34,22,19,23,29,2,4,9,4,11,24,11,34,22,11,39,21,1,19,37,28,5,2,2,9,17,32,22,3,5,19,39]:List Nat).map (decode 1)) (by decide +kernel)
theorem l4_4:Walk (⟨1,1,1,9,true⟩ : State) (⟨1,1,1,9,true⟩ : State) (tile 4 4) (tile 5 4):=
  check_sound _ _ _ _ (([39]:List Nat).map (decode 1)) (by decide +kernel)
theorem p4_5:Walk (⟨1,1,1,9,true⟩ : State) (⟨1,1,1,9,true⟩ : State) (fixed 4 5) (fixed 5 5):=
  check_sound _ _ _ _ (([39,39,39,39,39,39]:List Nat).map (decode 1)) (by decide +kernel)
theorem step4 (u v w z k:Nat):CompleteStep (row 4 u v w z k) (row 5 u v w z k):=by
  have h:=(appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk p4_0 (repeatWalk l4_0 (u+1))) p4_1) (repeatWalk l4_1 (v+1))) p4_2) (repeatWalk l4_2 (w+1))) p4_3) (repeatWalk l4_3 (z+1))) p4_4) (repeatWalk l4_4 (k+1))) p4_5)
  refine ⟨1,(⟨1,1,1,9,true⟩ : State),(rowPairs 5 u v w z k),by decide,?_,?_,?_,?_⟩
  · simpa only [row,rowPairs,List.append_assoc] using h
  · change Terminal (⟨1,1,1,9,true⟩ : State) (center 4)
    decide +kernel
  · simp only [row,rowPairs,List.append_assoc]
    rw [show terminalExtra (⟨1,1,1,9,true⟩ : State) (center 4)=none by rfl]
    simp only [Option.toList_none,List.append_nil]
  · change terminalCenter (⟨1,1,1,9,true⟩ : State) (center 4)=center 5
    decide +kernel
def A:List Nat:=[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2]
def B:List Nat:=[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17]
def C:List Nat:=[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,7,1]
theorem copies_rep (n k x:Nat):copies (List.replicate n x) k=List.replicate (n*k) x:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [copies,ih,←repSum,Nat.mul_succ,Nat.add_comm]
theorem output_shape (u v w z k:Nat):
    row 5 u v w z k=⟨A++List.replicate (u+8) 9++B++List.replicate (v+4) 18++C++List.replicate (w+9) 0++A++List.replicate (z+5) 9++B++List.replicate (k+7) 18,some 18⟩:=by
  change (⟨(A++List.replicate 1 9)++copies (List.replicate 1 9) (u+1)++
    (List.replicate 6 9++B)++copies (List.replicate 1 18) (v+1)++
    (List.replicate 3 18++C++List.replicate 2 0)++copies (List.replicate 1 0) (w+1)++
    (List.replicate 6 0++A)++copies (List.replicate 1 9) (z+1)++
    (List.replicate 4 9++B)++copies (List.replicate 1 18) (k+1)++
    List.replicate 6 18,some 18⟩:Word)=_
  simp only [copies_rep,Nat.one_mul,List.append_assoc,repJoin]
  rw [show 1+(u+1+6)=u+8 by omega,show v+1+3=v+4 by omega,
      show 2+(w+1+6)=w+9 by omega,show z+1+4=z+5 by omega,show k+1+6=k+7 by omega]
  rw [←repSum]
theorem walls : B=(A.map (fun q=>18-q)).reverse ∧ C.sum%9=0:=by decide +kernel
theorem homogeneous_source : ∀ i:Fin 5,tile 0 i.val=[9]:=by decide +kernel
#print axioms homogeneous_source
#print axioms output_shape
#print axioms walls
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms step4
end Fusion196.Recovery962P53HomogeneousAncestors
