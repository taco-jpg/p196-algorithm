import SingletonRelay
namespace Fusion196.AlternatingSeventeenToSeven
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repSum)
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def plusPort : State := ⟨1,1,0,9,true⟩
def minusPort : State := ⟨1,0,1,0,true⟩
def endPort : State := ⟨1,0,1,2,true⟩
def tileS (a b : Nat) : List Nat :=
  [4,9] ++ List.replicate a 9 ++ [14,9] ++ List.replicate b 9
def tileT (a b : Nat) : List Nat :=
  [14,14] ++ List.replicate a 9 ++ [4,4] ++ List.replicate b 9
def manyS : List (Nat × Nat) → List Nat
  | [] => []
  | (a,b)::xs => tileS a b ++ manyS xs
def manyT : List (Nat × Nat) → List Nat
  | [] => []
  | (a,b)::xs => tileT a b ++ manyT xs
def source (a : Nat) (xs : List (Nat × Nat)) : Word :=
  ⟨[17,9] ++ List.replicate a 9 ++ manyS xs ++ [1], some 18⟩
def target (a : Nat) (xs : List (Nat × Nat)) : Word :=
  ⟨[8,7] ++ List.replicate a 9 ++ manyT xs ++ [11,10], none⟩
theorem headWalk : Walk (initial 1) plusPort [17,9] [8,7] :=
  check_sound _ _ _ _ (([27,29] : List Nat).map (decode 1)) (by decide +kernel)
theorem lowWalk : Walk plusPort minusPort [4,9] [14,14] :=
  check_sound _ _ _ _ (([15,10] : List Nat).map (decode 1)) (by decide +kernel)
theorem highWalk : Walk minusPort plusPort [14,9] [4,4] :=
  check_sound _ _ _ _ (([24,29] : List Nat).map (decode 1)) (by decide +kernel)
theorem loopPlus : Walk plusPort plusPort [9] [9] :=
  check_sound _ _ _ _ (([29] : List Nat).map (decode 1)) (by decide +kernel)
theorem loopMinus : Walk minusPort minusPort [9] [9] :=
  check_sound _ _ _ _ (([10] : List Nat).map (decode 1)) (by decide +kernel)
theorem tailWalk : Walk plusPort endPort [1] [11] :=
  check_sound _ _ _ _ (([12] : List Nat).map (decode 1)) (by decide +kernel)
theorem copiesNine (n : Nat) : copies [9] n = List.replicate n 9 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies,ih,List.replicate_succ]
theorem tileWalk (a b : Nat) :
    Walk plusPort plusPort (tileS a b) (tileT a b) := by
  have h:=appendWalk (appendWalk (appendWalk lowWalk (repeatWalk loopMinus a)) highWalk) (repeatWalk loopPlus b)
  simpa only [tileS,tileT,copiesNine] using h
theorem manyWalk (xs : List (Nat × Nat)) : Walk plusPort plusPort (manyS xs) (manyT xs) := by
  induction xs with
  | nil => exact Walk.nil _
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    exact appendWalk (tileWalk a b) ih
theorem bridge (a : Nat) (xs : List (Nat × Nat)) : CompleteStep (source a xs) (target a xs) := by
  have h:=appendWalk (appendWalk (appendWalk headWalk (repeatWalk loopPlus a)) (manyWalk xs)) tailWalk
  refine ⟨1,endPort,[8,7] ++ List.replicate a 9 ++ manyT xs ++ [11],by decide,?_,?_,?_,?_⟩
  · simpa only [source,copiesNine] using h
  · change Terminal endPort (some 18)
    decide +kernel
  · have he : terminalExtra endPort (some 18) = some 10 := by decide +kernel
    simp only [target,source,he,Option.toList_some,List.append_assoc]
    rfl
  · change terminalCenter endPort (some 18)=none
    decide +kernel
theorem safe_source (a : Nat) (xs : List (Nat × Nat)) :
    ∃q,q∈(source a xs).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨17,?_,by decide,by decide⟩
  simp [source]
theorem safe_target (a : Nat) (xs : List (Nat × Nat)) :
    ∃q,q∈(target a xs).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨10,?_,by decide,by decide⟩
  simp [target]
def lport : State := ⟨0,0,1,-1,true⟩
def rport : State := ⟨0,1,0,-1,true⟩
def mass : List (Nat × Nat) → Nat
  | []=>0
  | (a,b)::xs => 2+a+2+b+mass xs

def target2 (a : Nat) (xs : List (Nat × Nat)) : Word :=
  ⟨[16,15] ++ List.replicate (a+mass xs) 9 ++ [3,2], none⟩
theorem headWalk2 : Walk (initial 0) lport [8,7] [16,15] :=
  check_sound _ _ _ _ (([0,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem hiWalk : Walk lport rport [14,14] [9,9] :=
  check_sound _ _ _ _ (([30,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem loWalk : Walk rport lport [4,4] [9,9] :=
  check_sound _ _ _ _ (([0,10] : List Nat).map (decode 0)) (by decide +kernel)
def endPort2 : State := ⟨0,1,1,-1,true⟩
theorem tailWalk2 : Walk lport endPort2 [11,10] [3,2] :=
  check_sound _ _ _ _ (([30,30] : List Nat).map (decode 0)) (by decide +kernel)
theorem loopL : Walk lport lport [9] [9] :=
  check_sound _ _ _ _ (([10] : List Nat).map (decode 0)) (by decide +kernel)
theorem loopR : Walk rport rport [9] [9] :=
  check_sound _ _ _ _ (([20] : List Nat).map (decode 0)) (by decide +kernel)

theorem tileWalk2 (a b : Nat) :
    Walk lport lport (tileT a b) (List.replicate (2+a+2+b) 9) := by
  have h:=appendWalk (appendWalk (appendWalk hiWalk (repeatWalk loopR a)) loWalk) (repeatWalk loopL b)
  change Walk lport lport ([14,14] ++ List.replicate a 9 ++ [4,4] ++ List.replicate b 9) _
  have e : ([9,9] ++ List.replicate a 9 ++ [9,9] ++ List.replicate b 9) = List.replicate (2+a+2+b) 9 := by
    change List.replicate 2 9 ++ List.replicate a 9 ++ List.replicate 2 9 ++ List.replicate b 9 = _
    rw [←repSum,←repSum,←repSum]
  simpa only [copiesNine,e] using h

theorem manyWalk2 (xs : List (Nat × Nat)) : Walk lport lport (manyT xs) (List.replicate (mass xs) 9) := by
  induction xs with
  | nil => exact Walk.nil _
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have h:=appendWalk (tileWalk2 a b) ih
    simpa only [manyT,mass,repSum] using h

theorem bridge2 (a : Nat) (xs : List (Nat × Nat)) : CompleteStep (target a xs) (target2 a xs) := by
  have h:=appendWalk (appendWalk (appendWalk headWalk2 (repeatWalk loopL a)) (manyWalk2 xs)) tailWalk2
  refine ⟨0,endPort2,[16,15] ++ List.replicate a 9 ++ List.replicate (mass xs) 9 ++ [3,2],by decide,?_,?_,?_,?_⟩
  · simpa only [target,copiesNine] using h
  · change Terminal endPort2 none
    decide +kernel
  · have he : terminalExtra endPort2 none = none := by decide +kernel
    simp only [target2,target,he,Option.toList_none,List.append_nil,List.append_assoc,repJoin]
  · change terminalCenter endPort2 none=none
    decide +kernel


def endPort3 : State := ⟨1,0,0,2,true⟩
def target3 (m : Nat) : Word :=
  ⟨[7,13,5] ++ List.replicate m 9 ++ [13,5], some 4⟩
theorem headWalk3 : Walk (initial 1) plusPort [16,15,9] [7,13,5] :=
  check_sound _ _ _ _ (([37,25,29] : List Nat).map (decode 1)) (by decide +kernel)
theorem tailWalk3 : Walk plusPort endPort3 [3,2] [13,5] :=
  check_sound _ _ _ _ (([3,2] : List Nat).map (decode 1)) (by decide +kernel)
theorem bridge3 (m : Nat) :
    CompleteStep ⟨[16,15] ++ List.replicate (m+1) 9 ++ [3,2],none⟩ (target3 m) := by
  have h:=appendWalk (appendWalk headWalk3 (repeatWalk loopPlus m)) tailWalk3
  refine ⟨1,endPort3,[7,13,5] ++ List.replicate m 9 ++ [13,5],by decide,?_,?_,?_,?_⟩
  · simpa only [copiesNine,List.replicate_succ,List.append_assoc] using h
  · change Terminal endPort3 none
    decide +kernel
  · have he : terminalExtra endPort3 none = none := by decide +kernel
    simp only [target3,he,Option.toList_none,List.append_nil]
  · change terminalCenter endPort3 none=some 4
    decide +kernel
theorem safe_target2 (a : Nat) (xs : List (Nat × Nat)) :
    ∃q,q∈(target2 a xs).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨16,?_,by decide,by decide⟩
  simp [target2]
theorem safe_target3 (m : Nat) :
    ∃q,q∈(target3 m).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨13,?_,by decide,by decide⟩
  simp [target3]
theorem bridge_final (a : Nat) (xs : List (Nat × Nat)) :
    CompleteStep (target2 (a+1) xs) (target3 (a+mass xs)) := by
  simpa only [target2,Nat.add_assoc,Nat.add_comm 1 (mass xs)] using bridge3 (a+mass xs)
#print axioms bridge
#print axioms bridge2
#print axioms bridge3
#print axioms bridge_final
#print axioms safe_source
#print axioms safe_target
#print axioms safe_target2
#print axioms safe_target3
end Fusion196.AlternatingSeventeenToSeven
