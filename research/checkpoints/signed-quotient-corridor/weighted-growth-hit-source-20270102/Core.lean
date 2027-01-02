import Std

/-! Finite arithmetic certificate for the weighted growth-hit source language.
Uncompiled source draft. The original decimal adapter and residue DP are in README.md. -/
namespace WeightedGrowthHitSource

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev State := Nat × Nat × Nat

def states : List State :=
  (List.range 2).flatMap fun l =>
    (List.range 2).flatMap fun h =>
      (List.range 10).map fun p => (l,h,p)

def potential (s : State) : Nat :=
  let values := #[1120399899, 1113787269, 1037075211, 908911323,
    748464687, 574318575, 403515605, 250755357, 127744449, 42699073,
    1693246627, 1687971053, 1661695309, 1599790921, 1489649889,
    1321456579, 1088807155, 789176551, 424232983, 1,
    1113787269, 1113787269, 1037075211, 908911323, 748464687,
    574318575, 403515605, 250755357, 127744449, 42699073,
    1997251677, 1991976103, 1965700359, 1903795971, 1793654939,
    1625461629, 1392812205, 1093181601, 728238033, 304005051]
  values[20*s.1+10*s.2.1+s.2.2]?.getD 0

def legal (s : State) (d H : Nat) : Bool :=
  let (l,h,p) := s
  decide (d+p ≤ 9 ∧ h ≤ d+l ∧ d+l ≤ 9+h ∧
    h ≤ d+H ∧ d+H ≤ 9+h)

def splitWeight (q : Nat) : Nat := 10 - ((q-9)+(9-q))

def row (s : State) : Nat :=
  (List.range 10).foldl (fun acc d =>
    (List.range 2).foldl (fun acc H =>
      if legal s d H then
        acc + splitWeight (d+9*s.2.1) * potential (s.2.1,H,d)
      else acc) acc) 0

def evenTerminal (s : State) : Nat :=
  if s.1 = s.2.1 ∧ s.2.2 ≤ 4 then 1 else 0

def oddTerminal (s : State) : Nat :=
  ((List.range 10).filter fun d =>
    decide (d+s.2.2 ≤ 9 ∧ d%2=s.2.1)).length

theorem finite_certificate :
    states.all (fun s => decide (row s ≤ 66*potential s ∧
      748464687*evenTerminal s ≤ potential s ∧
      42699073*oddTerminal s ≤ potential s)) = true := by decide

theorem startPotential : potential (0,1,0) = 1693246627 := by decide

theorem constants :
    1693246627 < 3*748464687 ∧
    1693246627 < 40*42699073 := by decide

theorem column_adapter (d h l H q : Int)
    (hq : q=d+9*h) :
    (0 ≤ q+l-10*h ∧ q+l-10*h ≤ 9 ∧
      0 ≤ q+H-10*h ∧ q+H-10*h ≤ 9) ↔
    (0 ≤ d-h+l ∧ d-h+l ≤ 9 ∧
      0 ≤ d-h+H ∧ d-h+H ≤ 9) := by omega

#print axioms finite_certificate
#print axioms startPotential
#print axioms constants
#print axioms column_adapter
end WeightedGrowthHitSource
