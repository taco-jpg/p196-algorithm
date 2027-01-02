import Lean
set_option warningAsError true
namespace ExactFlatTargetInverse

abbrev Port := Nat × Nat
abbrev GPort := Port × Nat
def ports : List Port := [(0,0),(0,1),(1,0),(1,1)]
def allG : List GPort := ports.flatMap fun p => (List.range 10).map fun h => (p,h)

def fEdge (p : Port) (y : Nat) : List Port :=
  (List.range 19).flatMap fun q =>
    (List.range 2).filterMap fun b =>
      if (q+b)/10 = p.2 ∧ (q+p.1)%10+(q+b)%10 = y then
        some ((q+p.1)/10,b) else none

def gEdge (p : GPort) (y : Nat) : List GPort :=
  (List.range 19).flatMap fun q =>
    (List.range 2).filterMap fun b =>
      if (q+b)/10 = p.1.2 ∧ (q+p.1.1)%10+p.2 = y then
        some (((q+p.1.1)/10,b),(q+b)%10) else none

def fScan (ss : List Port) (y : Nat) : List Port :=
  (ss.flatMap fun p => fEdge p y).eraseDups
def gScan (ss : List GPort) (y : Nat) : List GPort :=
  (ss.flatMap fun p => gEdge p y).eraseDups

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem flat_odd_singletons :
    ([1,3,5,7,9] : List Nat).all
      (fun d => ([0,0,d,0,0].foldl fScan ports).isEmpty) = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem growth_nonzero_singletons :
    ((List.range 9).map (· + 1)).all
      (fun d => ([0,0,d,0,0].foldl gScan allG).isEmpty) = true := by decide

theorem normalize (q u v a b lo hi : Nat)
    (hl : lo + 10*a = q+u) (hh : hi+10*v=q+b)
    (hlo : lo<10) (hhi : hi<10) :
    a=(q+u)/10 ∧ v=(q+b)/10 ∧ lo=(q+u)%10 ∧ hi=(q+b)%10 := by
  omega

#print axioms flat_odd_singletons
#print axioms growth_nonzero_singletons
#print axioms normalize
end ExactFlatTargetInverse
