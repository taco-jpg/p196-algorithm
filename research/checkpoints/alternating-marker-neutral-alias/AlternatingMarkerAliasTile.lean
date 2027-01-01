import MultiwallRecharge
namespace Fusion196.AlternatingMarkerAliasTile
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repeat_column)
set_option autoImplicit false
set_option warningAsError true

def source (a b:Nat):List Nat:=[14,9]++List.replicate a 9++[4,9]++List.replicate b 9
def middle (a b:Nat):List Nat:=[4,4]++List.replicate a 9++[14,14]++List.replicate b 9
def target (a b:Nat):List Nat:=[9,9]++List.replicate a 9++[9,9]++List.replicate b 9

theorem grow_tile (a b:Nat):Walk (decode 1 10) (decode 1 10) (source a b) (middle a b):=by
  have A:Walk (decode 1 10) (decode 1 29) [14,9] [4,4]:=
    check_sound _ _ _ _ [decode 1 24,decode 1 29] (by decide)
  have B:Walk (decode 1 29) (decode 1 29) (List.replicate a 9) (List.replicate a 9):=
    repeat_column _ _ _ _ (by decide) (by decide)
  have C:Walk (decode 1 29) (decode 1 10) [4,9] [14,14]:=
    check_sound _ _ _ _ [decode 1 15,decode 1 10] (by decide)
  have D:Walk (decode 1 10) (decode 1 10) (List.replicate b 9) (List.replicate b 9):=
    repeat_column _ _ _ _ (by decide) (by decide)
  simpa only [source,middle,List.append_assoc] using appendWalk (appendWalk (appendWalk A B) C) D

theorem flat_tile (a b:Nat):Walk (decode 0 20) (decode 0 20) (middle a b) (target a b):=by
  have A:Walk (decode 0 20) (decode 0 10) [4,4] [9,9]:=
    check_sound _ _ _ _ [decode 0 0,decode 0 10] (by decide)
  have B:Walk (decode 0 10) (decode 0 10) (List.replicate a 9) (List.replicate a 9):=
    repeat_column _ _ _ _ (by decide) (by decide)
  have C:Walk (decode 0 10) (decode 0 20) [14,14] [9,9]:=
    check_sound _ _ _ _ [decode 0 30,decode 0 20] (by decide)
  have D:Walk (decode 0 20) (decode 0 20) (List.replicate b 9) (List.replicate b 9):=
    repeat_column _ _ _ _ (by decide) (by decide)
  simpa only [middle,target,List.append_assoc] using appendWalk (appendWalk (appendWalk A B) C) D

def tape (f:Nat→Nat→List Nat):List (Nat×Nat)→List Nat
  | []=>[]
  | (a,b)::xs=>f a b++tape f xs

theorem grow_tape (xs:List (Nat×Nat)):
    Walk (decode 1 10) (decode 1 10) (tape source xs) (tape middle xs):=by
  induction xs with
  | nil=>exact Walk.nil _
  | cons x xs ih=>
    rcases x with ⟨a,b⟩
    exact appendWalk (grow_tile a b) ih

theorem flat_tape (xs:List (Nat×Nat)):
    Walk (decode 0 20) (decode 0 20) (tape middle xs) (tape target xs):=by
  induction xs with
  | nil=>exact Walk.nil _
  | cons x xs ih=>
    rcases x with ⟨a,b⟩
    exact appendWalk (flat_tile a b) ih

#print axioms grow_tile
#print axioms flat_tile
#print axioms grow_tape
#print axioms flat_tape
end Fusion196.AlternatingMarkerAliasTile
