import SingletonRelay
namespace Fusion196.AlternatingFiveToSparse
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repSum)
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lport : State := ⟨0,0,1,-1,true⟩
def rport : State := ⟨0,1,0,-1,true⟩
def tile (a b : Nat) : List Nat :=
  [14,14] ++ List.replicate a 9 ++ [4,4] ++ List.replicate b 9
def many : List (Nat × Nat) → List Nat
  | [] => []
  | (a,b)::xs => tile a b ++ many xs
def mass : List (Nat × Nat) → Nat
  | []=>0
  | (a,b)::xs => 2+a+2+b+mass xs

def source (a : Nat) (xs : List (Nat × Nat)) : Word :=
  ⟨[5,4] ++ List.replicate a 9 ++ many xs ++ [14], some 8⟩
def target (a : Nat) (xs : List (Nat × Nat)) : Word :=
  ⟨[10] ++ List.replicate (1+a+mass xs) 9 ++ [8], some 18⟩

theorem headWalk : Walk (initial 0) lport [5,4] [10,9] :=
  check_sound _ _ _ _ (([0,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem hiWalk : Walk lport rport [14,14] [9,9] :=
  check_sound _ _ _ _ (([30,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem loWalk : Walk rport lport [4,4] [9,9] :=
  check_sound _ _ _ _ (([0,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem tailWalk : Walk lport rport [14] [8] :=
  check_sound _ _ _ _ (([20] : List Nat).map (decode 0)) (by decide +kernel)
theorem loopL : Walk lport lport [9] [9] :=
  check_sound _ _ _ _ (([10] : List Nat).map (decode 0)) (by decide +kernel)
theorem loopR : Walk rport rport [9] [9] :=
  check_sound _ _ _ _ (([20] : List Nat).map (decode 0)) (by decide +kernel)

theorem copiesNine (n : Nat) : copies [9] n = List.replicate n 9 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies,ih,List.replicate_succ]

theorem tileWalk (a b : Nat) :
    Walk lport lport (tile a b) (List.replicate (2+a+2+b) 9) := by
  have h:=appendWalk (appendWalk (appendWalk hiWalk (repeatWalk loopR a)) loWalk) (repeatWalk loopL b)
  change Walk lport lport ([14,14] ++ List.replicate a 9 ++ [4,4] ++ List.replicate b 9) _
  have e : ([9,9] ++ List.replicate a 9 ++ [9,9] ++ List.replicate b 9) = List.replicate (2+a+2+b) 9 := by
    change List.replicate 2 9 ++ List.replicate a 9 ++ List.replicate 2 9 ++ List.replicate b 9 = _
    rw [←repSum,←repSum,←repSum]
  simpa only [copiesNine,e] using h

theorem manyWalk (xs : List (Nat × Nat)) : Walk lport lport (many xs) (List.replicate (mass xs) 9) := by
  induction xs with
  | nil => exact Walk.nil _
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have h:=appendWalk (tileWalk a b) ih
    simpa only [many,mass,repSum] using h

theorem bridge (a : Nat) (xs : List (Nat × Nat)) : CompleteStep (source a xs) (target a xs) := by
  have h:=appendWalk (appendWalk (appendWalk headWalk (repeatWalk loopL a)) (manyWalk xs)) tailWalk
  refine ⟨0,rport,[10,9] ++ List.replicate a 9 ++ List.replicate (mass xs) 9 ++ [8],by decide,?_,?_,?_,?_⟩
  · simpa only [source,copiesNine] using h
  · change Terminal rport (some 8)
    decide +kernel
  · have he : terminalExtra rport (some 8) = none := by decide +kernel
    simp only [target,source,he,Option.toList_none,List.append_nil]
    change [10] ++ List.replicate 1 9 ++ List.replicate a 9 ++ List.replicate (mass xs) 9 ++ [8] =
      [10] ++ List.replicate (1+a+mass xs) 9 ++ [8]
    simp only [List.append_assoc,repJoin,Nat.add_assoc]
  · change terminalCenter rport (some 8)=some 18
    decide +kernel

theorem safe_source (a : Nat) (xs : List (Nat × Nat)) :
    ∃q,q∈(source a xs).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨14,?_,by decide,by decide⟩
  simp [source]

theorem safe_target (a : Nat) (xs : List (Nat × Nat)) :
    ∃q,q∈(target a xs).pairs ∧ 9<q ∧ q≠11 := by
  refine ⟨10,?_,by decide,by decide⟩
  simp [target]

#print axioms bridge
#print axioms safe_source
#print axioms safe_target
end Fusion196.AlternatingFiveToSparse
