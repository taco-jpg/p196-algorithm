import Lean

namespace Run24Exterior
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap072 : (run states [0,7,2]).isEmpty = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap063 : (run states [0,6,3]).isEmpty = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap073 : (run states [0,7,3]).isEmpty = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cap173 : (run states [1,7,3]).isEmpty = true := by decide

theorem nineLoop : same (g start 9) start = true := by decide
theorem nineNoHigh :
    ((List.range 9).all fun v => (g start (v+10)).isEmpty) = true := by decide
theorem newEntry : same (run start [6,12,4]) hi = true := by decide
theorem highPump : same (run hi [12,10,10,1]) hi = true := by decide
theorem center : same (run hi [10,2,4]) lo = true := by decide
theorem lowPump : same (run lo [3,4,3,2]) lo = true := by decide
theorem newCap : (run lo [0,2,7,4]).isEmpty = true := by decide

#print axioms cap072
#print axioms highPump
#print axioms lowPump
#print axioms newCap
end Run24Exterior
