import MultiwallRecharge
import NeutralSwitchOriginal31
namespace Fusion196.NineClockTerminalResplit
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repeat_column)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def flags:List Nat:=[1,0,0,0,1,0,0,0,1]
def ports:List Nat:=[29,10,20,10,29,10,20,10,30]
def flag (t:Nat):Nat:=flags.getD t 0
def port (t:Nat):State:=decode (flag t) (ports.getD t 0)
def tileData:List (List Nat):=[[4,8,1,14,9],[14,12,9,6,4],[9,5,9,13,9],[9,12,9,6,9],[9,4,9,14,9],[9,14,14,4,4],[9,9,9,9,9],[9,9,9,9,9],[9,9,9,9,9],[0,0,0,0,0]]
def tailData:List (List Nat):=[[4,17,10,12,3,6,3,18,5,13,11,11,16,5],[14,12,9,4,6,9,9,12,14,9,6,4,9,12],[9,5,9,9,13,9,9,5,9,9,13,9,9,5],[9,12,9,9,6,9,9,12,9,9,6,9,9,11],[9,4,9,9,14,9,9,4,9,9,14,9,9,2],[9,14,14,9,4,4,9,14,14,9,4,4,9,12,3],[9,9,9,9,9,9,9,9,9,9,9,9,9,4,7],[9,9,9,9,9,9,9,9,9,9,9,9,9,9,14],[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def centerData:List (Option Nat):=[none,some 10,some 2,some 4,some 10,none,none,none,none,some 0]
def single (t:Nat):Nat:=if t=9 then 0 else 9
def tile (t:Nat)(b:Bool):List Nat:=if b then tileData.getD t [] else [single t]
def tiles (t:Nat):List Bool→List Nat
  | []=>[]
  | b::bs=>tile t b++tiles t bs
def tail (t:Nat):List Nat:=tailData.getD t []
def center (t:Nat):Option Nat:=centerData.getD t none
def attach (t:Nat)(xs:List Bool)(p:List Nat):Word:=⟨p++tiles t xs++tail t,center t⟩

theorem tileWalk0 (b:Bool):Walk (port 0) (port 0) (tile 0 b) (tile 1 b):=by
  cases b
  · exact repeat_column (port 0) (single 0) (single 1) 1 (by decide +kernel) (by decide +kernel)
  · exact check_sound _ _ _ _ [decode 1 4,decode 1 8,decode 1 12,decode 1 24,decode 1 29] (by decide +kernel)
theorem tilesWalk0 (xs:List Bool):Walk (port 0) (port 0) (tiles 0 xs) (tiles 1 xs):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons b bs ih=>exact appendWalk (tileWalk0 b) ih
theorem tailWalk0:Walk (port 0) (decode 1 5) (tail 0) [14,12,9,4,6,9,9,12,14,9,6,4,9,12]:=
  check_sound _ _ _ _ [decode 1 15,decode 1 38,decode 1 31,decode 1 22,decode 1 3,decode 1 6,decode 1 14,decode 1 28,decode 1 16,decode 1 34,decode 1 32,decode 1 32,decode 1 26,decode 1 5] (by decide +kernel)
theorem attachStep0 (xs:List Bool)(p q:List Nat)(hp:Walk (initial 1) (port 0) p q):
    CompleteStep (attach 0 xs p) (attach 1 xs q):=by
  refine ⟨1,decode 1 5,q++tiles 1 xs++[14,12,9,4,6,9,9,12,14,9,6,4,9,12],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk hp (tilesWalk0 xs)) tailWalk0
  · change Terminal (decode 1 5) (center 0)
    decide +kernel
  · change (q++tiles 1 xs++[14,12,9,4,6,9,9,12,14,9,6,4,9,12])++(terminalExtra (decode 1 5) (center 0)).toList=q++tiles 1 xs++tail 1
    simp only [List.append_assoc]
    rw [show [14,12,9,4,6,9,9,12,14,9,6,4,9,12]++(terminalExtra (decode 1 5) (center 0)).toList=tail 1 by decide +kernel]
  · change terminalCenter (decode 1 5) (center 0)=center 1
    decide +kernel

theorem tileWalk1 (b:Bool):Walk (port 1) (port 1) (tile 1 b) (tile 2 b):=by
  cases b
  · exact repeat_column (port 1) (single 1) (single 2) 1 (by decide +kernel) (by decide +kernel)
  · exact check_sound _ _ _ _ [decode 0 30,decode 0 20,decode 0 20,decode 0 0,decode 0 10] (by decide +kernel)
theorem tilesWalk1 (xs:List Bool):Walk (port 1) (port 1) (tiles 1 xs) (tiles 2 xs):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons b bs ih=>exact appendWalk (tileWalk1 b) ih
theorem tailWalk1:Walk (port 1) (decode 0 30) (tail 1) [9,5,9,9,13,9,9,5,9,9,13,9,9,5]:=
  check_sound _ _ _ _ [decode 0 30,decode 0 20,decode 0 20,decode 0 0,decode 0 10,decode 0 10,decode 0 10,decode 0 30,decode 0 20,decode 0 20,decode 0 0,decode 0 10,decode 0 10,decode 0 30] (by decide +kernel)
theorem attachStep1 (xs:List Bool)(p q:List Nat)(hp:Walk (initial 0) (port 1) p q):
    CompleteStep (attach 1 xs p) (attach 2 xs q):=by
  refine ⟨0,decode 0 30,q++tiles 2 xs++[9,5,9,9,13,9,9,5,9,9,13,9,9,5],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk hp (tilesWalk1 xs)) tailWalk1
  · change Terminal (decode 0 30) (center 1)
    decide +kernel
  · change (q++tiles 2 xs++[9,5,9,9,13,9,9,5,9,9,13,9,9,5])++(terminalExtra (decode 0 30) (center 1)).toList=q++tiles 2 xs++tail 2
    simp only [List.append_assoc]
    rw [show [9,5,9,9,13,9,9,5,9,9,13,9,9,5]++(terminalExtra (decode 0 30) (center 1)).toList=tail 2 by decide +kernel]
  · change terminalCenter (decode 0 30) (center 1)=center 2
    decide +kernel

theorem tileWalk2 (b:Bool):Walk (port 2) (port 2) (tile 2 b) (tile 3 b):=by
  cases b
  · exact repeat_column (port 2) (single 2) (single 3) 1 (by decide +kernel) (by decide +kernel)
  · exact check_sound _ _ _ _ [decode 0 20,decode 0 10,decode 0 10,decode 0 20,decode 0 20] (by decide +kernel)
theorem tilesWalk2 (xs:List Bool):Walk (port 2) (port 2) (tiles 2 xs) (tiles 3 xs):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons b bs ih=>exact appendWalk (tileWalk2 b) ih
theorem tailWalk2:Walk (port 2) (decode 0 0) (tail 2) [9,12,9,9,6,9,9,12,9,9,6,9,9,11]:=
  check_sound _ _ _ _ [decode 0 20,decode 0 10,decode 0 10,decode 0 10,decode 0 20,decode 0 20,decode 0 20,decode 0 10,decode 0 10,decode 0 10,decode 0 20,decode 0 20,decode 0 20,decode 0 0] (by decide +kernel)
theorem attachStep2 (xs:List Bool)(p q:List Nat)(hp:Walk (initial 0) (port 2) p q):
    CompleteStep (attach 2 xs p) (attach 3 xs q):=by
  refine ⟨0,decode 0 0,q++tiles 3 xs++[9,12,9,9,6,9,9,12,9,9,6,9,9,11],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk hp (tilesWalk2 xs)) tailWalk2
  · change Terminal (decode 0 0) (center 2)
    decide +kernel
  · change (q++tiles 3 xs++[9,12,9,9,6,9,9,12,9,9,6,9,9,11])++(terminalExtra (decode 0 0) (center 2)).toList=q++tiles 3 xs++tail 3
    simp only [List.append_assoc]
    rw [show [9,12,9,9,6,9,9,12,9,9,6,9,9,11]++(terminalExtra (decode 0 0) (center 2)).toList=tail 3 by decide +kernel]
  · change terminalCenter (decode 0 0) (center 2)=center 3
    decide +kernel

theorem tileWalk3 (b:Bool):Walk (port 3) (port 3) (tile 3 b) (tile 4 b):=by
  cases b
  · exact repeat_column (port 3) (single 3) (single 4) 1 (by decide +kernel) (by decide +kernel)
  · exact check_sound _ _ _ _ [decode 0 10,decode 0 20,decode 0 20,decode 0 10,decode 0 10] (by decide +kernel)
theorem tilesWalk3 (xs:List Bool):Walk (port 3) (port 3) (tiles 3 xs) (tiles 4 xs):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons b bs ih=>exact appendWalk (tileWalk3 b) ih
theorem tailWalk3:Walk (port 3) (decode 0 20) (tail 3) [9,4,9,9,14,9,9,4,9,9,14,9,9,2]:=
  check_sound _ _ _ _ [decode 0 10,decode 0 20,decode 0 20,decode 0 20,decode 0 10,decode 0 10,decode 0 10,decode 0 20,decode 0 20,decode 0 20,decode 0 10,decode 0 10,decode 0 10,decode 0 20] (by decide +kernel)
theorem attachStep3 (xs:List Bool)(p q:List Nat)(hp:Walk (initial 0) (port 3) p q):
    CompleteStep (attach 3 xs p) (attach 4 xs q):=by
  refine ⟨0,decode 0 20,q++tiles 4 xs++[9,4,9,9,14,9,9,4,9,9,14,9,9,2],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk hp (tilesWalk3 xs)) tailWalk3
  · change Terminal (decode 0 20) (center 3)
    decide +kernel
  · change (q++tiles 4 xs++[9,4,9,9,14,9,9,4,9,9,14,9,9,2])++(terminalExtra (decode 0 20) (center 3)).toList=q++tiles 4 xs++tail 4
    simp only [List.append_assoc]
    rw [show [9,4,9,9,14,9,9,4,9,9,14,9,9,2]++(terminalExtra (decode 0 20) (center 3)).toList=tail 4 by decide +kernel]
  · change terminalCenter (decode 0 20) (center 3)=center 4
    decide +kernel

theorem tileWalk4 (b:Bool):Walk (port 4) (port 4) (tile 4 b) (tile 5 b):=by
  cases b
  · exact repeat_column (port 4) (single 4) (single 5) 1 (by decide +kernel) (by decide +kernel)
  · exact check_sound _ _ _ _ [decode 1 29,decode 1 15,decode 1 10,decode 1 24,decode 1 29] (by decide +kernel)
theorem tilesWalk4 (xs:List Bool):Walk (port 4) (port 4) (tiles 4 xs) (tiles 5 xs):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons b bs ih=>exact appendWalk (tileWalk4 b) ih
theorem tailWalk4:Walk (port 4) (decode 1 13) (tail 4) [9,14,14,9,4,4,9,14,14,9,4,4,9,12]:=
  check_sound _ _ _ _ [decode 1 29,decode 1 15,decode 1 10,decode 1 10,decode 1 24,decode 1 29,decode 1 29,decode 1 15,decode 1 10,decode 1 10,decode 1 24,decode 1 29,decode 1 29,decode 1 13] (by decide +kernel)
theorem attachStep4 (xs:List Bool)(p q:List Nat)(hp:Walk (initial 1) (port 4) p q):
    CompleteStep (attach 4 xs p) (attach 5 xs q):=by
  refine ⟨1,decode 1 13,q++tiles 5 xs++[9,14,14,9,4,4,9,14,14,9,4,4,9,12],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk hp (tilesWalk4 xs)) tailWalk4
  · change Terminal (decode 1 13) (center 4)
    decide +kernel
  · change (q++tiles 5 xs++[9,14,14,9,4,4,9,14,14,9,4,4,9,12])++(terminalExtra (decode 1 13) (center 4)).toList=q++tiles 5 xs++tail 5
    simp only [List.append_assoc]
    rw [show [9,14,14,9,4,4,9,14,14,9,4,4,9,12]++(terminalExtra (decode 1 13) (center 4)).toList=tail 5 by decide +kernel]
  · change terminalCenter (decode 1 13) (center 4)=center 5
    decide +kernel

theorem tileWalk5 (b:Bool):Walk (port 5) (port 5) (tile 5 b) (tile 6 b):=by
  cases b
  · exact repeat_column (port 5) (single 5) (single 6) 1 (by decide +kernel) (by decide +kernel)
  · exact check_sound _ _ _ _ [decode 0 10,decode 0 30,decode 0 20,decode 0 0,decode 0 10] (by decide +kernel)
theorem tilesWalk5 (xs:List Bool):Walk (port 5) (port 5) (tiles 5 xs) (tiles 6 xs):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons b bs ih=>exact appendWalk (tileWalk5 b) ih
theorem tailWalk5:Walk (port 5) (decode 0 0) (tail 5) [9,9,9,9,9,9,9,9,9,9,9,9,9,4,7]:=
  check_sound _ _ _ _ [decode 0 10,decode 0 30,decode 0 20,decode 0 20,decode 0 0,decode 0 10,decode 0 10,decode 0 30,decode 0 20,decode 0 20,decode 0 0,decode 0 10,decode 0 10,decode 0 20,decode 0 0] (by decide +kernel)
theorem attachStep5 (xs:List Bool)(p q:List Nat)(hp:Walk (initial 0) (port 5) p q):
    CompleteStep (attach 5 xs p) (attach 6 xs q):=by
  refine ⟨0,decode 0 0,q++tiles 6 xs++[9,9,9,9,9,9,9,9,9,9,9,9,9,4,7],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk hp (tilesWalk5 xs)) tailWalk5
  · change Terminal (decode 0 0) (center 5)
    decide +kernel
  · change (q++tiles 6 xs++[9,9,9,9,9,9,9,9,9,9,9,9,9,4,7])++(terminalExtra (decode 0 0) (center 5)).toList=q++tiles 6 xs++tail 6
    simp only [List.append_assoc]
    rw [show [9,9,9,9,9,9,9,9,9,9,9,9,9,4,7]++(terminalExtra (decode 0 0) (center 5)).toList=tail 6 by decide +kernel]
  · change terminalCenter (decode 0 0) (center 5)=center 6
    decide +kernel

theorem tileWalk6 (b:Bool):Walk (port 6) (port 6) (tile 6 b) (tile 7 b):=by
  cases b
  · exact repeat_column (port 6) (single 6) (single 7) 1 (by decide +kernel) (by decide +kernel)
  · exact check_sound _ _ _ _ [decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20] (by decide +kernel)
theorem tilesWalk6 (xs:List Bool):Walk (port 6) (port 6) (tiles 6 xs) (tiles 7 xs):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons b bs ih=>exact appendWalk (tileWalk6 b) ih
theorem tailWalk6:Walk (port 6) (decode 0 0) (tail 6) [9,9,9,9,9,9,9,9,9,9,9,9,9,9,14]:=
  check_sound _ _ _ _ [decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 20,decode 0 0,decode 0 0] (by decide +kernel)
theorem attachStep6 (xs:List Bool)(p q:List Nat)(hp:Walk (initial 0) (port 6) p q):
    CompleteStep (attach 6 xs p) (attach 7 xs q):=by
  refine ⟨0,decode 0 0,q++tiles 7 xs++[9,9,9,9,9,9,9,9,9,9,9,9,9,9,14],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk hp (tilesWalk6 xs)) tailWalk6
  · change Terminal (decode 0 0) (center 6)
    decide +kernel
  · change (q++tiles 7 xs++[9,9,9,9,9,9,9,9,9,9,9,9,9,9,14])++(terminalExtra (decode 0 0) (center 6)).toList=q++tiles 7 xs++tail 7
    simp only [List.append_assoc]
    rw [show [9,9,9,9,9,9,9,9,9,9,9,9,9,9,14]++(terminalExtra (decode 0 0) (center 6)).toList=tail 7 by decide +kernel]
  · change terminalCenter (decode 0 0) (center 6)=center 7
    decide +kernel

theorem tileWalk7 (b:Bool):Walk (port 7) (port 7) (tile 7 b) (tile 8 b):=by
  cases b
  · exact repeat_column (port 7) (single 7) (single 8) 1 (by decide +kernel) (by decide +kernel)
  · exact check_sound _ _ _ _ [decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10] (by decide +kernel)
theorem tilesWalk7 (xs:List Bool):Walk (port 7) (port 7) (tiles 7 xs) (tiles 8 xs):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons b bs ih=>exact appendWalk (tileWalk7 b) ih
theorem tailWalk7:Walk (port 7) (decode 0 30) (tail 7) [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]:=
  check_sound _ _ _ _ [decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 10,decode 0 30] (by decide +kernel)
theorem attachStep7 (xs:List Bool)(p q:List Nat)(hp:Walk (initial 0) (port 7) p q):
    CompleteStep (attach 7 xs p) (attach 8 xs q):=by
  refine ⟨0,decode 0 30,q++tiles 8 xs++[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk hp (tilesWalk7 xs)) tailWalk7
  · change Terminal (decode 0 30) (center 7)
    decide +kernel
  · change (q++tiles 8 xs++[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9])++(terminalExtra (decode 0 30) (center 7)).toList=q++tiles 8 xs++tail 8
    simp only [List.append_assoc]
    rw [show [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]++(terminalExtra (decode 0 30) (center 7)).toList=tail 8 by decide +kernel]
  · change terminalCenter (decode 0 30) (center 7)=center 8
    decide +kernel

theorem tileWalk8 (b:Bool):Walk (port 8) (port 8) (tile 8 b) (tile 9 b):=by
  cases b
  · exact repeat_column (port 8) (single 8) (single 9) 1 (by decide +kernel) (by decide +kernel)
  · exact check_sound _ _ _ _ [decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30] (by decide +kernel)
theorem tilesWalk8 (xs:List Bool):Walk (port 8) (port 8) (tiles 8 xs) (tiles 9 xs):=by
  induction xs with
  |nil=>exact Walk.nil _
  |cons b bs ih=>exact appendWalk (tileWalk8 b) ih
theorem tailWalk8:Walk (port 8) (decode 1 30) (tail 8) [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:=
  check_sound _ _ _ _ [decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30,decode 1 30] (by decide +kernel)
theorem attachStep8 (xs:List Bool)(p q:List Nat)(hp:Walk (initial 1) (port 8) p q):
    CompleteStep (attach 8 xs p) (attach 9 xs q):=by
  refine ⟨1,decode 1 30,q++tiles 9 xs++[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide,?_,?_,?_,?_⟩
  · exact appendWalk (appendWalk hp (tilesWalk8 xs)) tailWalk8
  · change Terminal (decode 1 30) (center 8)
    decide +kernel
  · change (q++tiles 9 xs++[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])++(terminalExtra (decode 1 30) (center 8)).toList=q++tiles 9 xs++tail 9
    simp only [List.append_assoc]
    rw [show [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]++(terminalExtra (decode 1 30) (center 8)).toList=tail 9 by decide +kernel]
  · change terminalCenter (decode 1 30) (center 8)=center 9
    decide +kernel
theorem attach_step (t:Nat)(ht:t<9)(xs:List Bool)(p q:List Nat)(hp:Walk (initial (flag t)) (port t) p q):
    CompleteStep (attach t xs p) (attach (t+1) xs q):=by
  have h:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8:=by omega
  rcases h with h0|h1|h2|h3|h4|h5|h6|h7|h8
  · subst t;exact attachStep0 xs p q hp
  · subst t;exact attachStep1 xs p q hp
  · subst t;exact attachStep2 xs p q hp
  · subst t;exact attachStep3 xs p q hp
  · subst t;exact attachStep4 xs p q hp
  · subst t;exact attachStep5 xs p q hp
  · subst t;exact attachStep6 xs p q hp
  · subst t;exact attachStep7 xs p q hp
  · subst t;exact attachStep8 xs p q hp

theorem terminal_zero (xs:List Bool):tiles 9 xs=List.replicate (tiles 0 xs).length 0:=by
  induction xs with
  |nil=>rfl
  |cons b bs ih=>
    change tile 9 b++tiles 9 bs=List.replicate (tile 0 b++tiles 0 bs).length 0
    rw [ih,List.length_append]
    have H:tile 9 b=List.replicate (tile 0 b).length 0:=by cases b <;> decide +kernel
    rw [H,List.replicate_append_replicate]

#print axioms attach_step
#print axioms terminal_zero
end Fusion196.NineClockTerminalResplit
