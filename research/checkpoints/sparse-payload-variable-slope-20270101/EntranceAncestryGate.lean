import Std

/-! SOURCE_ONLY_UNCOMPILED.
Finite inverse carry-table certificate for entrance-ancestry-gate.md.
This file does not yet connect the local Int equations to Lychrel196.step.
The universal numerical ancestry argument remains paper-level.
-/
namespace SparseEntranceAncestry

abbrev Port := Int × Int
abbrev GState := Int × Int × Int
abbrev FTrace := Int × Int × List Int

def bits : List Int := [0, 1]

def fstep (c h q : Int) : List (Int × Int × Int) :=
  bits.flatMap fun x => bits.filterMap fun y =>
    let d := c - y - 10*x + 10*h
    let a := (q+d)/2
    let b := q-a
    let t := a+10*x-c
    if (q+d)%2 = 0 ∧ 0 ≤ a ∧ a ≤ 9 ∧ 0 ≤ b ∧ b ≤ 9 ∧ 0 ≤ t ∧ t ≤ 18 then
      some (x,y,t)
    else none

def fword (c h : Int) (qs : List Int) : List FTrace :=
  qs.foldl (fun traces q => traces.flatMap fun (c,h,rs) =>
    (fstep c h q).map fun (x,y,t) => (x,y,rs ++ [t])) [(c,h,[])]

def gstep (s : GState) (q : Int) : List GState :=
  let (c,h,H) := s
  let a := q-H
  bits.flatMap fun x => bits.filterMap fun y =>
    let J := a-c+y+10*x-10*h
    let t := a+10*x-c
    if 0 ≤ a ∧ a ≤ 9 ∧ 0 ≤ J ∧ J ≤ 9 ∧ 0 ≤ t ∧ t ≤ 18 then
      some (x,y,J)
    else none

def gword (ss : List GState) (qs : List Int) : List GState :=
  qs.foldl (fun states q => states.flatMap fun s => gstep s q) ss

def initial : List GState := [(0,1,1)]
def residual : List GState := [(1,0,0),(1,1,1)]

def ports (ts : List FTrace) : List Port := ts.map fun (x,y,_) => (x,y)

theorem oddF :
    ports (fword 0 0 [4,7,12,4,2]) = [(1,0)] ∧
    ports (fword 1 0 [4,12,4,2]) = [(1,0)] ∧
    ports (fword 1 0 [2]) = [(0,1)] ∧
    ports (fword 0 1 [5,2,5,2]) = [(0,1)] ∧
    fstep 0 1 0 = [(1,0,10)] ∧ fstep 1 0 0 = [] := by decide

theorem oddG : gword initial [4,7,12,4] = [] := by decide

theorem evenF :
    fword 0 0 [4,10,4,2] = [(0,0,[2,5,2,1])] ∧
    fword 0 0 [4,12,4,2] = [(0,0,[2,6,2,1])] ∧
    fword 0 0 [4,14,4,2] = [(0,0,[2,7,2,1])] ∧
    fword 0 0 [5,4,5,2] = [(0,0,[2,12,2,1])] ∧
    fword 0 0 [5,2,5,2] = [(0,0,[2,11,2,1])] ∧
    fword 0 0 [5,0,5,2] = [(0,0,[2,10,2,1])] ∧
    fstep 0 0 0 = [(0,0,0)] := by decide

theorem evenFirstG :
    gword initial [4,10,4] = [] ∧
    gword initial [4,12,4] = [] ∧
    gword initial [4,14,4] = [] := by decide

theorem evenSecondG :
    gword initial [2,5,2,1] = [] ∧
    gword initial [2,6,2,1] = [] ∧
    gword initial [2,7,2,1] = [] := by decide

theorem secondF :
    fword 0 0 [2,5,2,1] = [(0,0,[1,2,11,0])] ∧
    fword 0 0 [2,6,2,1] = [(0,1,[1,3,1,0])] ∧
    fword 0 0 [2,7,2,1] = [(0,0,[1,3,11,0])] ∧
    fword 0 0 [2,10,2,1] = [(0,1,[1,5,1,0])] ∧
    fword 0 0 [2,11,2,1] = [(0,0,[1,5,11,0])] ∧
    fword 0 0 [2,12,2,1] = [(0,1,[1,6,1,0])] := by decide

theorem thirdF : fstep 0 0 1 = [(0,1,0)] := by decide

theorem thirdG :
    (gword initial [1,2,11,0]).all (fun x => decide (x ∈ residual)) = true ∧
    gword initial [1,3,1,0] = [] ∧
    gword initial [1,3,11,0] = [] ∧
    gword residual [1,2,11,0] = [] ∧
    gword residual [1,3,1,0] = [] ∧
    gword residual [1,3,11,0] = [] ∧
    gword residual [1,5,1,0] = [] ∧
    gword residual [1,5,11,0] = [] ∧
    gword residual [1,6,1,0] = [] := by decide

#print axioms oddF
#print axioms oddG
#print axioms evenF
#print axioms evenFirstG
#print axioms evenSecondG
#print axioms secondF
#print axioms thirdF
#print axioms thirdG

end SparseEntranceAncestry
