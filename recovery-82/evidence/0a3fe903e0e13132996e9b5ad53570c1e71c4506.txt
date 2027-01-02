import SingletonRelay
namespace Fusion196.D7PairSparseAncestry
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound repSum)
open Fusion196.SingletonRelay (repJoin)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def prefixData : List (List Nat) := [[10,14,9,2,1,2,8,9,2,8,3,7,4,6,6,4,10,9,8,4,9],
[1,6,4,12,3,3,10,17,11,10,11,10,11,10,12,10,5,0,18,12,14],
[2,12,9,4,7,7,1,16,4,2,4,2,4,2,6,1,11,1,17,6,9],
[5,4,9,9,14,14,3,12,9,4,8,4,8,4,12,3,2,4,14,14,9],
[10,9,9,9,9,9,8,4,9,9,16,8,16,9,4,7,4,9,9,9,9],
[1,0,9,9,9,9,18,12,14,9,6,15,15,6,14,11,11,14,9,9,9],
[2,1,9,9,9,9,17,6,9,9,14,11,11,14,9,4,4,9,9,9,9],
[4,3,9,9,9,9,14,14,9,9,9,4,4,9,9,9,9,9,9,9,9],
[8,7,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],
[16,15,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],
[7,13,5,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]]
def tileData : List (List Nat) := [[16,16,2,2,9,9,9,9],
[6,14,9,4,12,9,9,9],
[14,8,9,10,4,9,9,9],
[8,18,9,0,10,9,9,9],
[18,16,9,2,0,9,9,9],
[8,16,6,12,2,10,9,9],
[18,12,14,4,6,0,9,9],
[17,6,9,9,12,1,9,9],
[14,14,9,9,4,4,9,9],
[9,9,9,9,9,9,9,9],
[9,9,9,9,9,9,9,9]]
def suffixData : List (List Nat) := [[14,10,9,8,5,3,3,5,2,6,1,7,0,1,7,8,16,9,3],
[4,6,0,18,13,8,6,8,7,8,7,8,7,1,8,15,15,6,13],
[9,12,1,17,7,17,12,16,14,16,14,16,14,2,17,11,11,14,6],
[9,4,4,14,16,15,6,14,10,14,10,14,9,6,15,4,4,9,14],
[9,9,9,9,14,11,14,9,2,10,2,9,9,14,10,9,9,9,8],
[9,9,9,9,4,7,7,4,12,3,3,12,9,4,6,0,9,9,18,17],
[9,9,9,9,9,14,14,9,4,7,7,4,9,9,12,1,9,9,17,16],
[9,9,9,9,9,9,9,9,9,14,14,9,9,9,4,4,9,9,15,14],
[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,11,10],
[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,3,2],
[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,13,5]]
def suffixOutData : List (List Nat) := [[4,6,0,18,13,8,6,8,7,8,7,8,7,1,8,15,15,6,13],
[9,12,1,17,7,17,12,16,14,16,14,16,14,2,17,11,11,14,6],
[9,4,4,14,16,15,6,14,10,14,10,14,9,6,15,4,4,9,14],
[9,9,9,9,14,11,14,9,2,10,2,9,9,14,10,9,9,9,8],
[9,9,9,9,4,7,7,4,12,3,3,12,9,4,6,0,9,9,18],
[9,9,9,9,9,14,14,9,4,7,7,4,9,9,12,1,9,9,17,16],
[9,9,9,9,9,9,9,9,9,14,14,9,9,9,4,4,9,9,15,14],
[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,11,10],
[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,3,2],
[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,13,5],
[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,6,11]]
def centers : List (Option Nat) := [none,some 6,some 14,some 8,some 18,none,none,none,none,none,some 4]
def clocks : List Nat := [1,0,0,0,1,0,0,0,0,1,0]
def portData : List Nat := [10,20,10,20,10,20,10,10,10,29,10]
def endData : List Nat := [3,20,10,20,19,30,30,30,30,2,0]
def p (t : Nat) := prefixData.getD t []
def base (t : Nat) := tileData.getD t []
def tail (t : Nat) := suffixData.getD t []
def tailOut (t : Nat) := suffixOutData.getD t []
def center (t : Nat) := centers.getD t none
def clock (t : Nat) := clocks.getD t 0
def port (t : Nat) := decode (clock t) (portData.getD t 0)
def endPort (t : Nat) := decode (clock t) (endData.getD t 0)
def tiles (t : Nat) : List Nat → List Nat
 | []=>[]
 | a::xs => (base t ++ List.replicate a 9) ++ tiles t xs
def root (t a : Nat) (xs : List Nat) : Word :=
 ⟨p t ++ List.replicate a 9 ++ tiles t xs ++ tail t, center t⟩
def transmitted (t a : Nat) (xs : List Nat) : List Nat :=
 p (t+1) ++ List.replicate a 9 ++ tiles (t+1) xs ++ tailOut t

theorem copiesNine (n : Nat) : copies [9] n = List.replicate n 9 := by
 induction n with
 | zero => rfl
 | succ n ih => simp [copies,ih,List.replicate_succ]

theorem pw0 : Walk (initial 1) (port 0) (p 0) (p 1) :=
 check_sound _ _ _ _ (([31,24,29,2,1,2,8,9,2,8,3,7,4,6,6,15,20,29,8,15,10] : List Nat).map (decode 1)) (by decide +kernel)
theorem bw0 : Walk (port 0) (port 0) (base 0) (base 1) :=
 check_sound _ _ _ _ (([37,26,2,13,10,10,10,10] : List Nat).map (decode 1)) (by decide +kernel)
theorem lw0 : Walk (port 0) (port 0) [9] [9] :=
 check_sound _ _ _ _ (([10] : List Nat).map (decode 1)) (by decide +kernel)
theorem sw0 : Walk (port 0) (endPort 0) (tail 0) (tailOut 0) :=
 check_sound _ _ _ _ (([35,20,29,8,5,3,3,5,2,6,1,7,0,1,7,19,26,29,3] : List Nat).map (decode 1)) (by decide +kernel)
theorem tw0 (a : Nat) : Walk (port 0) (port 0)
    (base 0 ++ List.replicate a 9) (base 1 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw0 (repeatWalk lw0 a)
theorem aw0 (xs : List Nat) : Walk (port 0) (port 0) (tiles 0 xs) (tiles 1 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw0 a) ih
theorem step0 (a : Nat) (xs : List Nat) : CompleteStep (root 0 a xs) (root 1 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw0 (repeatWalk lw0 a)) (aw0 xs)) sw0
 refine ⟨1,endPort 0,transmitted 0 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 0) (center 0)
   decide +kernel
 · change transmitted 0 a xs ++ (terminalExtra (endPort 0) (center 0)).toList = (root 1 a xs).pairs
   have he : terminalExtra (endPort 0) (center 0) = none := by decide +kernel
   have hs : tailOut 0 ++ (none : Option Nat).toList = tail 1 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 0) (center 0) = center 1
   decide +kernel

theorem pw1 : Walk (initial 0) (port 1) (p 1) (p 2) :=
 check_sound _ _ _ _ (([0,0,10,20,0,10,30,30,30,30,30,30,30,30,30,20,0,10,30,30,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem bw1 : Walk (port 1) (port 1) (base 1) (base 2) :=
 check_sound _ _ _ _ (([10,20,20,10,20,20,20,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem lw1 : Walk (port 1) (port 1) [9] [9] :=
 check_sound _ _ _ _ (([20] : List Nat).map (decode 0)) (by decide +kernel)
theorem sw1 : Walk (port 1) (endPort 1) (tail 1) (tailOut 1) :=
 check_sound _ _ _ _ (([0,0,10,30,20,0,0,0,0,0,0,0,0,0,10,30,20,10,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem tw1 (a : Nat) : Walk (port 1) (port 1)
    (base 1 ++ List.replicate a 9) (base 2 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw1 (repeatWalk lw1 a)
theorem aw1 (xs : List Nat) : Walk (port 1) (port 1) (tiles 1 xs) (tiles 2 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw1 a) ih
theorem step1 (a : Nat) (xs : List Nat) : CompleteStep (root 1 a xs) (root 2 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw1 (repeatWalk lw1 a)) (aw1 xs)) sw1
 refine ⟨0,endPort 1,transmitted 1 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 1) (center 1)
   decide +kernel
 · change transmitted 1 a xs ++ (terminalExtra (endPort 1) (center 1)).toList = (root 2 a xs).pairs
   have he : terminalExtra (endPort 1) (center 1) = none := by decide +kernel
   have hs : tailOut 1 ++ (none : Option Nat).toList = tail 2 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 1) (center 1) = center 2
   decide +kernel

theorem pw2 : Walk (initial 0) (port 2) (p 2) (p 3) :=
 check_sound _ _ _ _ (([10,20,20,0,0,0,10,20,0,0,0,0,0,0,0,10,20,10,20,10,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem bw2 : Walk (port 2) (port 2) (base 2) (base 3) :=
 check_sound _ _ _ _ (([20,10,10,20,10,10,10,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem lw2 : Walk (port 2) (port 2) [9] [9] :=
 check_sound _ _ _ _ (([10] : List Nat).map (decode 0)) (by decide +kernel)
theorem sw2 : Walk (port 2) (endPort 2) (tail 2) (tailOut 2) :=
 check_sound _ _ _ _ (([10,20,10,20,10,30,30,30,30,30,30,30,20,10,30,30,30,20,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem tw2 (a : Nat) : Walk (port 2) (port 2)
    (base 2 ++ List.replicate a 9) (base 3 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw2 (repeatWalk lw2 a)
theorem aw2 (xs : List Nat) : Walk (port 2) (port 2) (tiles 2 xs) (tiles 3 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw2 a) ih
theorem step2 (a : Nat) (xs : List Nat) : CompleteStep (root 2 a xs) (root 3 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw2 (repeatWalk lw2 a)) (aw2 xs)) sw2
 refine ⟨0,endPort 2,transmitted 2 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 2) (center 2)
   decide +kernel
 · change transmitted 2 a xs ++ (terminalExtra (endPort 2) (center 2)).toList = (root 3 a xs).pairs
   have he : terminalExtra (endPort 2) (center 2) = none := by decide +kernel
   have hs : tailOut 2 ++ (none : Option Nat).toList = tail 3 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 2) (center 2) = center 3
   decide +kernel

theorem pw3 : Walk (initial 0) (port 3) (p 3) (p 4) :=
 check_sound _ _ _ _ (([0,10,10,10,30,20,10,20,20,0,0,0,0,10,20,0,0,10,30,20,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem bw3 : Walk (port 3) (port 3) (base 3) (base 4) :=
 check_sound _ _ _ _ (([10,20,20,10,20,20,20,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem lw3 : Walk (port 3) (port 3) [9] [9] :=
 check_sound _ _ _ _ (([20] : List Nat).map (decode 0)) (by decide +kernel)
theorem sw3 : Walk (port 3) (endPort 3) (tail 3) (tailOut 3) :=
 check_sound _ _ _ _ (([20,0,10,30,30,20,10,30,30,30,30,20,20,10,20,0,10,10,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem tw3 (a : Nat) : Walk (port 3) (port 3)
    (base 3 ++ List.replicate a 9) (base 4 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw3 (repeatWalk lw3 a)
theorem aw3 (xs : List Nat) : Walk (port 3) (port 3) (tiles 3 xs) (tiles 4 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw3 a) ih
theorem step3 (a : Nat) (xs : List Nat) : CompleteStep (root 3 a xs) (root 4 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw3 (repeatWalk lw3 a)) (aw3 xs)) sw3
 refine ⟨0,endPort 3,transmitted 3 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 3) (center 3)
   decide +kernel
 · change transmitted 3 a xs ++ (terminalExtra (endPort 3) (center 3)).toList = (root 4 a xs).pairs
   have he : terminalExtra (endPort 3) (center 3) = none := by decide +kernel
   have hs : tailOut 3 ++ (none : Option Nat).toList = tail 4 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 3) (center 3) = center 4
   decide +kernel

theorem pw4 : Walk (initial 1) (port 4) (p 4) (p 5) :=
 check_sound _ _ _ _ (([20,29,29,29,29,29,8,15,10,10,26,19,26,29,4,7,15,10,10,10,10] : List Nat).map (decode 1)) (by decide +kernel)
theorem bw4 : Walk (port 4) (port 4) (base 4) (base 5) :=
 check_sound _ _ _ _ (([39,26,29,2,11,10,10,10] : List Nat).map (decode 1)) (by decide +kernel)
theorem lw4 : Walk (port 4) (port 4) [9] [9] :=
 check_sound _ _ _ _ (([10] : List Nat).map (decode 1)) (by decide +kernel)
theorem sw4 : Walk (port 4) (endPort 4) (tail 4) (tailOut 4) :=
 check_sound _ _ _ _ (([10,10,10,10,35,32,24,29,13,20,13,10,10,35,20,29,29,29,19] : List Nat).map (decode 1)) (by decide +kernel)
theorem tw4 (a : Nat) : Walk (port 4) (port 4)
    (base 4 ++ List.replicate a 9) (base 5 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw4 (repeatWalk lw4 a)
theorem aw4 (xs : List Nat) : Walk (port 4) (port 4) (tiles 4 xs) (tiles 5 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw4 a) ih
theorem step4 (a : Nat) (xs : List Nat) : CompleteStep (root 4 a xs) (root 5 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw4 (repeatWalk lw4 a)) (aw4 xs)) sw4
 refine ⟨1,endPort 4,transmitted 4 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 4) (center 4)
   decide +kernel
 · change transmitted 4 a xs ++ (terminalExtra (endPort 4) (center 4)).toList = (root 5 a xs).pairs
   have he : terminalExtra (endPort 4) (center 4) = some 17 := by decide +kernel
   have hs : tailOut 4 ++ (some 17 : Option Nat).toList = tail 5 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 4) (center 4) = center 5
   decide +kernel

theorem pw5 : Walk (initial 0) (port 5) (p 5) (p 6) :=
 check_sound _ _ _ _ (([0,10,10,10,10,10,30,30,20,20,10,30,20,10,30,30,30,20,20,20,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem bw5 : Walk (port 5) (port 5) (base 5) (base 6) :=
 check_sound _ _ _ _ (([10,20,10,20,10,20,20,20] : List Nat).map (decode 0)) (by decide +kernel)
theorem lw5 : Walk (port 5) (port 5) [9] [9] :=
 check_sound _ _ _ _ (([20] : List Nat).map (decode 0)) (by decide +kernel)
theorem sw5 : Walk (port 5) (endPort 5) (tail 5) (tailOut 5) :=
 check_sound _ _ _ _ (([20,20,20,20,0,0,0,10,20,0,10,20,20,0,0,10,10,10,30,30] : List Nat).map (decode 0)) (by decide +kernel)
theorem tw5 (a : Nat) : Walk (port 5) (port 5)
    (base 5 ++ List.replicate a 9) (base 6 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw5 (repeatWalk lw5 a)
theorem aw5 (xs : List Nat) : Walk (port 5) (port 5) (tiles 5 xs) (tiles 6 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw5 a) ih
theorem step5 (a : Nat) (xs : List Nat) : CompleteStep (root 5 a xs) (root 6 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw5 (repeatWalk lw5 a)) (aw5 xs)) sw5
 refine ⟨0,endPort 5,transmitted 5 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 5) (center 5)
   decide +kernel
 · change transmitted 5 a xs ++ (terminalExtra (endPort 5) (center 5)).toList = (root 6 a xs).pairs
   have he : terminalExtra (endPort 5) (center 5) = none := by decide +kernel
   have hs : tailOut 5 ++ (none : Option Nat).toList = tail 6 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 5) (center 5) = center 6
   decide +kernel

theorem pw6 : Walk (initial 0) (port 6) (p 6) (p 7) :=
 check_sound _ _ _ _ (([0,10,10,10,10,10,20,10,10,10,30,30,30,20,20,0,10,10,10,10,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem bw6 : Walk (port 6) (port 6) (base 6) (base 7) :=
 check_sound _ _ _ _ (([30,30,20,0,0,10,10,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem lw6 : Walk (port 6) (port 6) [9] [9] :=
 check_sound _ _ _ _ (([10] : List Nat).map (decode 0)) (by decide +kernel)
theorem sw6 : Walk (port 6) (endPort 6) (tail 6) (tailOut 6) :=
 check_sound _ _ _ _ (([10,10,10,10,10,30,20,20,0,0,0,10,10,10,20,10,10,10,30,30] : List Nat).map (decode 0)) (by decide +kernel)
theorem tw6 (a : Nat) : Walk (port 6) (port 6)
    (base 6 ++ List.replicate a 9) (base 7 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw6 (repeatWalk lw6 a)
theorem aw6 (xs : List Nat) : Walk (port 6) (port 6) (tiles 6 xs) (tiles 7 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw6 a) ih
theorem step6 (a : Nat) (xs : List Nat) : CompleteStep (root 6 a xs) (root 7 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw6 (repeatWalk lw6 a)) (aw6 xs)) sw6
 refine ⟨0,endPort 6,transmitted 6 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 6) (center 6)
   decide +kernel
 · change transmitted 6 a xs ++ (terminalExtra (endPort 6) (center 6)).toList = (root 7 a xs).pairs
   have he : terminalExtra (endPort 6) (center 6) = none := by decide +kernel
   have hs : tailOut 6 ++ (none : Option Nat).toList = tail 7 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 6) (center 6) = center 7
   decide +kernel

theorem pw7 : Walk (initial 0) (port 7) (p 7) (p 8) :=
 check_sound _ _ _ _ (([0,10,10,10,10,10,30,20,20,20,20,0,10,10,10,10,10,10,10,10,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem bw7 : Walk (port 7) (port 7) (base 7) (base 8) :=
 check_sound _ _ _ _ (([20,10,10,10,20,10,10,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem lw7 : Walk (port 7) (port 7) [9] [9] :=
 check_sound _ _ _ _ (([10] : List Nat).map (decode 0)) (by decide +kernel)
theorem sw7 : Walk (port 7) (endPort 7) (tail 7) (tailOut 7) :=
 check_sound _ _ _ _ (([10,10,10,10,10,10,10,10,10,30,20,20,20,20,0,10,10,10,30,30] : List Nat).map (decode 0)) (by decide +kernel)
theorem tw7 (a : Nat) : Walk (port 7) (port 7)
    (base 7 ++ List.replicate a 9) (base 8 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw7 (repeatWalk lw7 a)
theorem aw7 (xs : List Nat) : Walk (port 7) (port 7) (tiles 7 xs) (tiles 8 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw7 a) ih
theorem step7 (a : Nat) (xs : List Nat) : CompleteStep (root 7 a xs) (root 8 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw7 (repeatWalk lw7 a)) (aw7 xs)) sw7
 refine ⟨0,endPort 7,transmitted 7 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 7) (center 7)
   decide +kernel
 · change transmitted 7 a xs ++ (terminalExtra (endPort 7) (center 7)).toList = (root 8 a xs).pairs
   have he : terminalExtra (endPort 7) (center 7) = none := by decide +kernel
   have hs : tailOut 7 ++ (none : Option Nat).toList = tail 8 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 7) (center 7) = center 8
   decide +kernel

theorem pw8 : Walk (initial 0) (port 8) (p 8) (p 9) :=
 check_sound _ _ _ _ (([0,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem bw8 : Walk (port 8) (port 8) (base 8) (base 9) :=
 check_sound _ _ _ _ (([30,20,20,20,0,10,10,10] : List Nat).map (decode 0)) (by decide +kernel)
theorem lw8 : Walk (port 8) (port 8) [9] [9] :=
 check_sound _ _ _ _ (([10] : List Nat).map (decode 0)) (by decide +kernel)
theorem sw8 : Walk (port 8) (endPort 8) (tail 8) (tailOut 8) :=
 check_sound _ _ _ _ (([10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,30,30] : List Nat).map (decode 0)) (by decide +kernel)
theorem tw8 (a : Nat) : Walk (port 8) (port 8)
    (base 8 ++ List.replicate a 9) (base 9 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw8 (repeatWalk lw8 a)
theorem aw8 (xs : List Nat) : Walk (port 8) (port 8) (tiles 8 xs) (tiles 9 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw8 a) ih
theorem step8 (a : Nat) (xs : List Nat) : CompleteStep (root 8 a xs) (root 9 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw8 (repeatWalk lw8 a)) (aw8 xs)) sw8
 refine ⟨0,endPort 8,transmitted 8 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 8) (center 8)
   decide +kernel
 · change transmitted 8 a xs ++ (terminalExtra (endPort 8) (center 8)).toList = (root 9 a xs).pairs
   have he : terminalExtra (endPort 8) (center 8) = none := by decide +kernel
   have hs : tailOut 8 ++ (none : Option Nat).toList = tail 9 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 8) (center 8) = center 9
   decide +kernel

theorem pw9 : Walk (initial 1) (port 9) (p 9) (p 10) :=
 check_sound _ _ _ _ (([37,25,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29] : List Nat).map (decode 1)) (by decide +kernel)
theorem bw9 : Walk (port 9) (port 9) (base 9) (base 10) :=
 check_sound _ _ _ _ (([29,29,29,29,29,29,29,29] : List Nat).map (decode 1)) (by decide +kernel)
theorem lw9 : Walk (port 9) (port 9) [9] [9] :=
 check_sound _ _ _ _ (([29] : List Nat).map (decode 1)) (by decide +kernel)
theorem sw9 : Walk (port 9) (endPort 9) (tail 9) (tailOut 9) :=
 check_sound _ _ _ _ (([29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,3,2] : List Nat).map (decode 1)) (by decide +kernel)
theorem tw9 (a : Nat) : Walk (port 9) (port 9)
    (base 9 ++ List.replicate a 9) (base 10 ++ List.replicate a 9) := by
 simpa only [copiesNine] using appendWalk bw9 (repeatWalk lw9 a)
theorem aw9 (xs : List Nat) : Walk (port 9) (port 9) (tiles 9 xs) (tiles 10 xs) := by
 induction xs with
 | nil => exact Walk.nil _
 | cons a xs ih => exact appendWalk (tw9 a) ih
theorem step9 (a : Nat) (xs : List Nat) : CompleteStep (root 9 a xs) (root 10 a xs) := by
 have h:=appendWalk (appendWalk (appendWalk pw9 (repeatWalk lw9 a)) (aw9 xs)) sw9
 refine ⟨1,endPort 9,transmitted 9 a xs,by decide,?_,?_,?_,?_⟩
 · simpa only [root,transmitted,copiesNine] using h
 · change Terminal (endPort 9) (center 9)
   decide +kernel
 · change transmitted 9 a xs ++ (terminalExtra (endPort 9) (center 9)).toList = (root 10 a xs).pairs
   have he : terminalExtra (endPort 9) (center 9) = none := by decide +kernel
   have hs : tailOut 9 ++ (none : Option Nat).toList = tail 10 := by decide +kernel
   simp only [transmitted,root,he,List.append_assoc,hs]
 · change terminalCenter (endPort 9) (center 9) = center 10
   decide +kernel

theorem safe_row (t a : Nat) (xs : List Nat) (ht : t<11) : ∃q,q∈(root t a xs).pairs ∧ 9<q ∧ q≠11 := by
 have hh : t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10 := by omega
 rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · refine ⟨10,?_,by decide,by decide⟩
   have h : 10 ∈ p 0 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))
 · refine ⟨12,?_,by decide,by decide⟩
   have h : 12 ∈ p 1 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))
 · refine ⟨12,?_,by decide,by decide⟩
   have h : 12 ∈ p 2 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))
 · refine ⟨14,?_,by decide,by decide⟩
   have h : 14 ∈ p 3 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))
 · refine ⟨10,?_,by decide,by decide⟩
   have h : 10 ∈ p 4 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))
 · refine ⟨18,?_,by decide,by decide⟩
   have h : 18 ∈ p 5 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))
 · refine ⟨17,?_,by decide,by decide⟩
   have h : 17 ∈ p 6 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))
 · refine ⟨14,?_,by decide,by decide⟩
   have h : 14 ∈ p 7 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))
 · refine ⟨10,?_,by decide,by decide⟩
   have h : 10 ∈ tail 8 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inr h
 · refine ⟨16,?_,by decide,by decide⟩
   have h : 16 ∈ p 9 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))
 · refine ⟨13,?_,by decide,by decide⟩
   have h : 13 ∈ p 10 := by decide +kernel
   simp only [root,List.mem_append]
   exact Or.inl (Or.inl (Or.inl h))

def mass : List Nat → Nat
 | []=>0
 | a::xs => 8+a+mass xs
theorem tiles_final (xs : List Nat) : tiles 10 xs = List.replicate (mass xs) 9 := by
 induction xs with
 | nil => rfl
 | cons a xs ih =>
    change List.replicate 8 9 ++ List.replicate a 9 ++ tiles 10 xs = _
    rw [ih,←repSum,←repSum]
    rfl
theorem source_shape (a : Nat) (xs : List Nat) : root 0 a xs =
 ⟨[10,14,9,2,1,2,8,9,2,8,3,7,4,6,6,4,10,9,8,4,9] ++ List.replicate a 9 ++ tiles 0 xs ++ [14,10,9,8,5,3,3,5,2,6,1,7,0,1,7,8,16,9,3],none⟩ := by rfl
theorem final_shape (a : Nat) (xs : List Nat) : root 10 a xs =
 ⟨[7,13,5] ++ List.replicate (36+a+mass xs) 9 ++ [13,5],some 4⟩ := by
 have hp : p 10 = [7,13,5] ++ List.replicate 18 9 := by decide +kernel
 have hs : tail 10 = List.replicate 18 9 ++ [13,5] := by decide +kernel
 have hc : center 10 = some 4 := by decide +kernel
 simp only [root,hp,hs,hc,tiles_final,List.append_assoc,repJoin]
 rw [show 18 + a + (mass xs + 18) = 36 + a + mass xs by omega]
#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms step4
#print axioms step5
#print axioms step6
#print axioms step7
#print axioms step8
#print axioms step9
#print axioms safe_row
#print axioms tiles_final
#print axioms source_shape
#print axioms final_shape
end Fusion196.D7PairSparseAncestry
