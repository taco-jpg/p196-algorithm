import Lean

namespace Run25Center
-- Source-only finite local certificate; not a formalization of the decimal reduction.
abbrev St := Nat × Nat × Nat

def states : List St :=
  (List.range 19).flatMap fun p =>
    (List.range 2).flatMap fun a =>
      ((List.range 2).filter fun _ => if a == 0 then decide (p <= 9) else decide (p >= 9)).map
        fun b => (p,a,b)

def gOne (v : Nat) (st : St) : List St :=
  let (p,a,b) := st
  (List.range 2).flatMap fun d =>
    ((List.range 19).filter fun r =>
      (p+d)/10 == b && r+a+p+d == v+10*(b+(r+a)/10)).map
        fun r => (r,(r+a)/10,d)

def g (st : List St) (v : Nat) : List St := st.flatMap (gOne v)
def run (st : List St) (w : List Nat) : List St := w.foldl g st

def same (xs ys : List St) : Bool :=
  xs.all (fun x => ys.contains x) && ys.all (fun x => xs.contains x)

def start : List St := [(9,0,1)]
def hi : List St := [(9,1,0)]
def lo : List St := [(2,0,0),(12,1,0),(1,0,1),(11,1,1)]
def closed (st : List St) : List St :=
  st.filter fun (r,c,d) => r % 2 == 0 && c == d

def overlap : List Nat := [15,14,13,3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uniqueOverlapInlet :
    same (states.filter fun s => !(run [s] overlap).isEmpty) hi = true := by decide

theorem overlapPump : same (run hi overlap) hi = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uniqueHighInlet :
    same (states.filter fun s => !(run [s] [12,10,10,1]).isEmpty) hi = true := by decide

def centerChoices : List Nat :=
  (List.range 15).filter fun a =>
    !(run hi [a,2,14-a]).isEmpty &&
    !(closed (run hi [15,14,13,15-a,a+2])).isEmpty

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uniqueDualCenter : centerChoices = [12] := by decide

theorem center12Low : same (run hi [12,2,2]) lo = true := by decide
theorem center12True : same (closed (run hi [15,14,13,3,14])) [(4,0,0)] = true := by decide

theorem capA : (run lo [0,2,7,4]).isEmpty = true := by decide
theorem capB : (run lo [0,1,6,4]).isEmpty = true := by decide
theorem capC : (run lo [0,0,5,4]).isEmpty = true := by decide

#print axioms uniqueOverlapInlet
#print axioms uniqueDualCenter
#print axioms center12True
end Run25Center
