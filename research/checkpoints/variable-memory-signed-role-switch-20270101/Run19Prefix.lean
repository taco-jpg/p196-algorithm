import Std

/- Run 19 local inverse table certificate. Source only; not compiled here.
   The analytic decimal-to-table reduction is in run19.md. -/
namespace Run19Prefix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def digits : List Nat := List.range 19
def bits : List Nat := [0, 1]
abbrev FState := Nat × Nat × List Nat
abbrev GState := Nat × Nat × Nat

def fStep (v : Nat) (first : Bool) (st : FState) : List FState :=
  let (a,b,past) := st
  digits.flatMap fun r =>
    bits.filterMap fun d =>
      let c := (r+a)/10
      if (!first || decide (r > 0)) && ((r+d)/10 == b) &&
          (2*r+a+d == v+10*(b+c)) then
        some (c,d,past ++ [r])
      else none

def fRun (q : List Nat) : List FState :=
  match q with
  | [] => [(0,0,[])]
  | v :: vs => vs.foldl (fun st w => st.flatMap (fStep w false))
      (fStep v true (0,0,[]))

def gStep (v : Nat) (st : GState) : List GState :=
  let (p,a,b) := st
  bits.flatMap fun d =>
    digits.filterMap fun r =>
      let c := (r+a)/10
      if ((p+d)/10 == b) && (r+a+p+d == v+10*(b+c)) then
        some (r,c,d)
      else none

def gRun (q : List Nat) : List GState :=
  match q with
  | [] => []
  | v :: vs => vs.foldl (fun st w => st.flatMap (gStep w))
      (digits.filterMap fun r =>
        if (decide (r > 0)) && (1+r%10 == v) then some (r,r/10,1) else none)

def q0 : List Nat := [10,8,12,6,10,10,9,6,10]
def q1 : List Nat := [5,4,6,3,5,5,4,13,4]
def q2 : List Nat := [2,12,2,11,12,2,2,6,12]
def q3 : List Nat := [1,6,1,5,16,0,11,2,16]

theorem f0 : fRun q0 = [(0,1,q1)] := by decide
theorem f1 : fRun q1 = [(1,0,q2)] := by decide
theorem f2 : fRun q2 = [(1,0,q3)] := by decide
theorem f3 : fRun q3 = [] := by decide
theorem g0Large : gRun (q0 ++ [10]) = [] := by decide
theorem g0Small : gRun (q0 ++ [3,2]) = [] := by decide
theorem g1 : gRun q1 = [] := by decide
theorem g2 : gRun q2 = [] := by decide
theorem g3 : gRun q3 = [] := by decide

end Run19Prefix
