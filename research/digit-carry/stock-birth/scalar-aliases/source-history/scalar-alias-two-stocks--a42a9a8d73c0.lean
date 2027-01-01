import SingletonRelay
namespace Fusion196.ScalarAliasTwoStocks
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound)
set_option autoImplicit false
set_option warningAsError true
def flatSource (u v:Nat):Word:=⟨[1]++copies [2] u++[2,0,18,16]++copies [16] v,some 16⟩
def growSource (u v:Nat):Word:=⟨[11]++copies [11] u++[11,9,7,7]++copies [7] v,none⟩
def target (u v:Nat):Word:=⟨[2]++copies [4] u++[4,1,17,14]++copies [14] v,some 14⟩
def f0:State:=⟨0,0,0,-1,true⟩
def f1:State:=⟨0,1,1,-1,true⟩
def g0:State:=⟨1,1,1,2,true⟩
def g1:State:=⟨1,0,0,7,true⟩
theorem fw0:Walk (initial 0) f0 [1] [2]:=
  check_sound _ _ _ _ [decode 0 0] (by decide +kernel)
theorem fw1:Walk f0 f0 [2] [4]:=
  check_sound _ _ _ _ [decode 0 0] (by decide +kernel)
theorem fw2:Walk f0 f1 [2,0,18,16] [4,1,17,14]:=
  check_sound _ _ _ _ (([0,10,30,30]:List Nat).map (decode 0)) (by decide +kernel)
theorem fw3:Walk f1 f1 [16] [14]:=
  check_sound _ _ _ _ [decode 0 30] (by decide +kernel)
theorem gw0:Walk (initial 1) g0 [11] [2]:=
  check_sound _ _ _ _ [decode 1 32] (by decide +kernel)
theorem gw1:Walk g0 g0 [11] [4]:=
  check_sound _ _ _ _ [decode 1 32] (by decide +kernel)
theorem gw2:Walk g0 g1 [11,9,7,7] [4,1,17,14]:=
  check_sound _ _ _ _ (([21,29,7,7]:List Nat).map (decode 1)) (by decide +kernel)
theorem gw3:Walk g1 g1 [7] [14]:=
  check_sound _ _ _ _ [decode 1 7] (by decide +kernel)
theorem flat_step (u v:Nat):CompleteStep (flatSource u v) (target u v):=by
  have h:=appendWalk (appendWalk (appendWalk fw0 (repeatWalk fw1 u)) fw2) (repeatWalk fw3 v)
  refine ⟨0,f1,(target u v).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [flatSource,target,List.append_assoc] using h
  · change Terminal f1 (some 16)
    decide +kernel
  · simp [flatSource,terminalExtra,f1]
  · change terminalCenter f1 (some 16)=some 14
    decide +kernel
theorem grow_step (u v:Nat):CompleteStep (growSource u v) (target u v):=by
  have h:=appendWalk (appendWalk (appendWalk gw0 (repeatWalk gw1 u)) gw2) (repeatWalk gw3 v)
  refine ⟨1,g1,(target u v).pairs,by decide,?_,?_,?_,?_⟩
  · simpa only [growSource,target,List.append_assoc] using h
  · change Terminal g1 none
    decide +kernel
  · simp [growSource,terminalExtra,g1]
  · change terminalCenter g1 none=some 14
    decide +kernel
theorem coalesces (u v:Nat):
    CompleteStep (flatSource u v) (target u v) ∧
    CompleteStep (growSource u v) (target u v):=
  ⟨flat_step u v,grow_step u v⟩
#print axioms flat_step
#print axioms grow_step
#print axioms coalesces
end Fusion196.ScalarAliasTwoStocks
