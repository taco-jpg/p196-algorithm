import Std

/- Run20 finite local inverse-port certificate, source only.
   The original decimal reduction and full paper induction are in run20.md. -/
namespace Run20Ports
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev State := Nat × Nat × Nat

def step (v : Nat) (st : State) : List State :=
  let (p,a,b) := st
  [0,1].flatMap fun d =>
    (List.range 19).filterMap fun r =>
      let c := (r+a)/10
      if ((p+d)/10 == b) && (r+a+p+d == v+10*(b+c)) then
        some (r,c,d)
      else none

def run (st : List State) (word : List Nat) : List State :=
  word.foldl (fun acc v => acc.flatMap (step v)) st

def same (a b : List State) : Bool :=
  (a.all fun x => b.contains x) && (b.all fun x => a.contains x)

def A0 : List State := [(3,0,0),(2,0,1),(12,1,1),(13,1,0)]
def A1 : List State := [(2,0,0),(1,0,1),(11,1,1),(12,1,0)]
def A2 : List State := [(1,0,0),(0,0,1),(10,1,1),(11,1,0)]

theorem nineLoop : run [(9,0,1)] [9] = [(9,0,1)] := by decide
theorem noHigh :
    ((List.range 9).all fun v => (run [(9,0,1)] [v+10]).isEmpty) = true := by decide
theorem entrance :
    same (run [(9,0,1)] [8,12,6,10,10,9,6,10,8,12,6]) A0 = true := by decide

theorem keep0 : same (run A0 [10,10]) A0 = true := by decide
theorem keep1 : same (run A1 [10,10]) A1 = true := by decide
theorem keep2 : same (run A2 [10,10]) A2 = true := by decide
theorem shift0 : same (run A0 [11,10]) A1 = true := by decide
theorem shift1 : same (run A1 [11,10]) A2 = true := by decide
theorem shift2 : run A2 [11,10] = [] := by decide

theorem center00 : run A0 [10,3,2] = [] := by decide
theorem center01 : run A0 [11,3,1] = [] := by decide
theorem center10 : run A1 [10,3,2] = [] := by decide
theorem center11 : run A1 [11,3,1] = [] := by decide
theorem center20 : run A2 [10,3,2] = [] := by decide
theorem center21 : run A2 [11,3,1] = [] := by decide

end Run20Ports
