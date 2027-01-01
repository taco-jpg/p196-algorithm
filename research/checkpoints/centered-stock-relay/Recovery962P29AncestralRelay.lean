import P29NeutralOddRelay
namespace Fusion196.Recovery962P29AncestralRelay
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.P29NeutralOddRelay (A0 B0 C0 A1 B1 C1 A2 B2 C2)
open Fusion196.MultiwallRecharge (decode check_sound repeat_column repSum)
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def P10:List Nat:=[10,2,5,11,3,11,5,13,8,12,0,2,13,9,5,2,0,7,4,8,3,2,11,4,9,9,9,14,9]
def B10:List Nat:=[9,4,9,9,9,14,7,16,15,10,14,11,18,16,13,9,5,16,18,6,10,5,13,7,15,7,13,16,8]
def C10:List Nat:=[8,16,13,7,15,7,13,5,10,6,18,16,5,9,13,16,18,11,14,10,15,16,7,14,9,9,9,4,9]
def old (u v w k:Nat):Word:=⟨P10++List.replicate (u+4) 9++B10++List.replicate (v+6) 18++C10++List.replicate (w+5) 9++[16,2,7]++copies [2,7] k,none⟩
def a (u v w k:Nat):Word:=⟨A0++List.replicate (u+5) 9++B0++List.replicate (v+5) 18++C0++List.replicate (w+5) 9++[6,9,9]++copies [9,9] k,some 14⟩
def b (u v w k:Nat):Word:=⟨A1++List.replicate (u+13) 9++B1++List.replicate (v+5) 18++C1++List.replicate (w+9) 9++[14,9,9]++copies [9,9] k,some 8⟩
def c (u v w k:Nat):Word:=⟨A2++List.replicate (u+13) 9++B2++List.replicate (v+5) 18++C2++List.replicate (w+9) 0++[9,9,9]++copies [9,9] k,some 18⟩
theorem gA:Walk (initial 1) (⟨1,1,0,9,true⟩ : State) (P10) (A0):=
  check_sound _ _ _ _ (([20,2,16,21,14,21,16,23,19,22,0,13,23,29,5,2,0,7,4,8,3,13,21,15,10,10,10,24,29]:List Nat).map (decode 1)) (by decide +kernel)
theorem gB:Walk (⟨1,1,0,9,true⟩ : State) (⟨1,1,1,9,true⟩ : State) (B10++[18]) ([9]++B0):=
  check_sound _ _ _ _ (([29,15,10,10,10,24,18,37,36,31,35,32,39,37,23,29,16,37,28,17,20,16,23,18,25,18,34,26,19,39]:List Nat).map (decode 1)) (by decide +kernel)
theorem gLast:Walk (⟨1,1,1,9,true⟩ : State) (⟨1,1,0,8,true⟩ : State) ([18]) ([18]):=
  check_sound _ _ _ _ (([28]:List Nat).map (decode 1)) (by decide +kernel)
theorem gC:Walk (⟨1,1,0,8,true⟩ : State) (⟨1,0,1,0,true⟩ : State) (C10) (C0):=
  check_sound _ _ _ _ (([19,37,23,18,25,18,23,16,20,17,39,26,16,10,34,37,39,32,35,31,36,26,18,24,29,29,29,15,10]:List Nat).map (decode 1)) (by decide +kernel)
theorem gGuard:Walk (⟨1,0,1,0,true⟩ : State) (⟨1,0,0,7,true⟩ : State) ([16,2,7]) ([6,9,9]):=
  check_sound _ _ _ _ (([26,2,7]:List Nat).map (decode 1)) (by decide +kernel)
theorem gLoop:Walk (⟨1,0,0,7,true⟩ : State) (⟨1,0,0,7,true⟩ : State) ([2,7]) ([9,9]):=
  check_sound _ _ _ _ (([2,7]:List Nat).map (decode 1)) (by decide +kernel)
theorem fA:Walk (initial 0) (⟨0,0,1,-1,true⟩ : State) (A0) (A1++List.replicate 4 9):=
  check_sound _ _ _ _ (([0,0,0,0,0,0,10,10,30,20,0,0,0,10,20,0,0,10,30,30,20,0,0,10,20,20,20,0,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem fB:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (B0) (List.replicate 4 9++B1):=
  check_sound _ _ _ _ (([30,20,20,20,10,30,30,20,0,0,10,30,30,20,10,30,30,30,20,0,10,10,30,30,30,30,30,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem fC:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) (C0) (C1++List.replicate 4 9):=
  check_sound _ _ _ _ (([30,30,30,30,30,30,20,20,0,10,30,30,30,20,10,30,30,20,0,0,10,30,30,20,10,10,10,30,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem fGuard:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) ([6,9,9]) ([14,9,9]):=
  check_sound _ _ _ _ (([10,10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem fLoop:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,0,1,-1,true⟩ : State) ([9,9]) ([9,9]):=
  check_sound _ _ _ _ (([10,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem ffA:Walk (initial 0) (⟨0,0,1,-1,true⟩ : State) (A1) (A2):=
  check_sound _ _ _ _ (([0,10,30,30,30,30,20,20,0,0,0,10,20,10,30,20,10,20,0,0,10,20,10,20,10]:List Nat).map (decode 0)) (by decide +kernel)
theorem ffB:Walk (⟨0,0,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (B1) (B2):=
  check_sound _ _ _ _ (([20,10,20,10,30,30,20,10,20,0,10,20,10,30,30,30,20,20,0,0,0,0,10,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem ffC:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,1,-1,true⟩ : State) (C1) (C2):=
  check_sound _ _ _ _ (([30,20,0,0,0,0,10,10,30,30,30,20,10,20,0,10,20,10,30,30,20,10,20,10,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem ffGuard:Walk (⟨0,1,1,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) ([14,9,9]) ([9,9,9]):=
  check_sound _ _ _ _ (([20,20,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem ffLoop:Walk (⟨0,1,0,-1,true⟩ : State) (⟨0,1,0,-1,true⟩ : State) ([9,9]) ([9,9]):=
  check_sound _ _ _ _ (([20,20]:List Nat).map (decode 0)) (by decide +kernel)
theorem stepG (u v w k:Nat):CompleteStep (old u v w k) (a u v w k):=by
  have h:=(appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk gA (repeat_column (⟨1,1,0,9,true⟩ : State) 9 9 (u+4) (by decide +kernel) (by decide +kernel))) gB) (repeat_column (⟨1,1,1,9,true⟩ : State) 18 18 (v+4) (by decide +kernel) (by decide +kernel))) gLast) gC) (repeat_column (⟨1,0,1,0,true⟩ : State) 9 9 (w+5) (by decide +kernel) (by decide +kernel))) gGuard) (repeatWalk gLoop k))
  refine ⟨1,(⟨1,0,0,7,true⟩ : State),(a u v w k).pairs,by decide,?_,?_,?_,?_⟩
  · change Walk _ _ (old u v w k).pairs (a u v w k).pairs
    change Walk _ _ (P10++List.replicate (u+4) 9++(B10++List.replicate 1 18)++List.replicate (v+4) 18++List.replicate 1 18++C10++List.replicate (w+5) 9++[16,2,7]++copies [2,7] k)
      (A0++List.replicate (u+4) 9++(List.replicate 1 9++B0)++List.replicate (v+4) 18++List.replicate 1 18++C0++List.replicate (w+5) 9++[6,9,9]++copies [9,9] k) at h
    simp only [List.append_assoc,repJoin] at h
    rw [show u+4+1=u+5 by omega,show 1+(v+4)+1=v+6 by omega,show v+4+1=v+5 by omega] at h
    simpa only [old,a,List.append_assoc] using h
  · change Terminal (⟨1,0,0,7,true⟩ : State) (none)
    decide +kernel
  · change (a u v w k).pairs++[]=_
    simp
  · change terminalCenter (⟨1,0,0,7,true⟩ : State) (none)=(some 14)
    decide +kernel
theorem stepF (u v w k:Nat):CompleteStep (a u v w k) (b u v w k):=by
  have h:=(appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk fA (repeat_column (⟨0,0,1,-1,true⟩ : State) 9 9 (u+5) (by decide +kernel) (by decide +kernel))) fB) (repeat_column (⟨0,1,1,-1,true⟩ : State) 18 18 (v+5) (by decide +kernel) (by decide +kernel))) fC) (repeat_column (⟨0,1,0,-1,true⟩ : State) 9 9 (w+5) (by decide +kernel) (by decide +kernel))) fGuard) (repeatWalk fLoop k))
  refine ⟨0,(⟨0,0,1,-1,true⟩ : State),(b u v w k).pairs,by decide,?_,?_,?_,?_⟩
  · change Walk _ _ (a u v w k).pairs (b u v w k).pairs
    simp only [List.append_assoc,repJoin] at h
    rw [show 4+(u+5+4)=u+13 by omega,show 4+(w+5)=w+9 by omega] at h
    simpa only [a,b,List.append_assoc] using h
  · change Terminal (⟨0,0,1,-1,true⟩ : State) (some 14)
    decide +kernel
  · change (b u v w k).pairs++[]=_
    simp
  · change terminalCenter (⟨0,0,1,-1,true⟩ : State) (some 14)=(some 8)
    decide +kernel
theorem stepFF (u v w k:Nat):CompleteStep (b u v w k) (c u v w k):=by
  have h:=(appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk (appendWalk ffA (repeat_column (⟨0,0,1,-1,true⟩ : State) 9 9 (u+13) (by decide +kernel) (by decide +kernel))) ffB) (repeat_column (⟨0,1,1,-1,true⟩ : State) 18 18 (v+5) (by decide +kernel) (by decide +kernel))) ffC) (repeat_column (⟨0,1,1,-1,true⟩ : State) 9 0 (w+9) (by decide +kernel) (by decide +kernel))) ffGuard) (repeatWalk ffLoop k))
  refine ⟨0,(⟨0,1,0,-1,true⟩ : State),(c u v w k).pairs,by decide,?_,?_,?_,?_⟩
  · change Walk _ _ (b u v w k).pairs (c u v w k).pairs
    simpa only [b,c,List.append_assoc] using h
  · change Terminal (⟨0,1,0,-1,true⟩ : State) (some 8)
    decide +kernel
  · change (c u v w k).pairs++[]=_
    simp
  · change terminalCenter (⟨0,1,0,-1,true⟩ : State) (some 8)=(some 18)
    decide +kernel
#print axioms stepG
#print axioms stepF
#print axioms stepFF
end Fusion196.Recovery962P29AncestralRelay
