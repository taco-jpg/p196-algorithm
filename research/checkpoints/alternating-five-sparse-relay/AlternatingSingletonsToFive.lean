import SingletonRelay
namespace Fusion196.AlternatingSingletonsToFive
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repSum)
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def plusPort : State := ⟨1,1,0,9,true⟩
def minusPort : State := ⟨1,0,1,0,true⟩
def endPort : State := ⟨1,0,0,4,true⟩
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
  ⟨[14,9] ++ List.replicate a 9 ++ manyS xs ++ [4], none⟩
def target (a : Nat) (xs : List (Nat × Nat)) : Word :=
  ⟨[5,4] ++ List.replicate a 9 ++ manyT xs ++ [14], some 8⟩
theorem headWalk : Walk (initial 1) plusPort [14,9] [5,4] :=
  check_sound _ _ _ _ (([24,29] : List Nat).map (decode 1)) (by decide +kernel)
theorem lowWalk : Walk plusPort minusPort [4,9] [14,14] :=
  check_sound _ _ _ _ (([15,10] : List Nat).map (decode 1)) (by decide +kernel)
theorem highWalk : Walk minusPort plusPort [14,9] [4,4] :=
  check_sound _ _ _ _ (([24,29] : List Nat).map (decode 1)) (by decide +kernel)
theorem loopPlus : Walk plusPort plusPort [9] [9] :=
  check_sound _ _ _ _ (([29] : List Nat).map (decode 1)) (by decide +kernel)
theorem loopMinus : Walk minusPort minusPort [9] [9] :=
  check_sound _ _ _ _ (([10] : List Nat).map (decode 1)) (by decide +kernel)
theorem tailWalk : Walk plusPort endPort [4] [14] :=
  check_sound _ _ _ _ (([4] : List Nat).map (decode 1)) (by decide +kernel)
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
  refine ⟨1,endPort,[5,4] ++ List.replicate a 9 ++ manyT xs ++ [14],by decide,?_,?_,?_,?_⟩
  · simpa only [source,copiesNine] using h
  · change Terminal endPort none
    decide +kernel
  · have he : terminalExtra endPort none = none := by decide +kernel
    simp only [target,source,he,Option.toList_none,List.append_nil]
  · change terminalCenter endPort none=some 8
    decide +kernel
theorem safe_source (a : Nat) (xs : List (Nat × Nat)) :
    ∃q,q∈(source a xs).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨14,?_,by decide,by decide⟩
  simp [source]
theorem safe_target (a : Nat) (xs : List (Nat × Nat)) :
    ∃q,q∈(target a xs).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨14,?_,by decide,by decide⟩
  simp [target]
#print axioms bridge
#print axioms safe_source
#print axioms safe_target
end Fusion196.AlternatingSingletonsToFive
