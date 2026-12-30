import Std

/-! Research specification for the exact W20/scalar T240 construction.
This file supplies the executable local predicate only. No accepted junction,
global lifting theorem, ordinary Lychrel seed, or P196 verdict is asserted.
The original physical equations are from the retained moving_scalar_seam.py.
-/
namespace W20ScalarT240

def leftRows : List (List Nat) := [
  [17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],
  [12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],
  [6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],
  [10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],
  [2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],
  [3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],
  [7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],
  [8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]
]

def leftRow (t : Nat) : List Nat := leftRows.getD (t % 8) []
def scalar (t : Nat) : Nat := ([8,16,14,10,2,4] : List Nat).getD (t % 6) 0
def clock (t : Nat) : Nat := if t % 2 = 0 then 1 else 0
def advance (t : Nat) : Nat := if t % 4 = 0 then 1 else 0
def cut (t : Nat) : Nat := (t + 3) / 4

def norm : List Nat → Nat → List Nat × Nat
  | [], c => ([], c)
  | x :: xs, c =>
    let r := norm xs ((x + c) / 10)
    ((x + c) % 10 :: r.1, r.2)

def leftLow (t j : Nat) : Nat :=
  let r := leftRow t
  let c := (norm (r ++ r) 0).2
  (norm (r.take (j % 20)) c).2

def leftHigh (t j : Nat) : Nat :=
  let r := leftRow t
  let c := (norm (r.reverse ++ r.reverse) 0).2
  (norm (r.drop (j % 20)).reverse c).2

def leftHighDigit (t j : Nat) : Nat :=
  ((leftRow t).getD (j % 20) 0 + leftHigh t (j + 1)) % 10

def scalarCarry (t : Nat) : Nat := if 10 ≤ scalar t then 1 else 0
def scalarDigit (t : Nat) : Nat := (scalar t + scalarCarry t) % 10

def rawWindow (width t : Nat) (src : List Nat) : List Nat :=
  let low := (norm src (leftLow t (cut t))).1
  let high := (norm src.reverse (scalarCarry t)).1.reverse
  let g := clock t
  let cells := (List.range width).map fun i =>
    low.getD i 0 +
      (if g = 0 then high.getD i 0
       else if i = 0 then leftHighDigit t (cut t + 19)
       else high.getD (i - 1) 0)
  let last := scalarDigit t +
    (if g = 0 then scalarDigit t else high.getD (width - 1) 0)
  cells ++ [last]

/-- Actual finite-window normalization with both physical carry exits.
No free inward carries occur in this checker. -/
def edgeB (width t : Nat) (src dst : List Nat) : Bool :=
  let nt := (t + 1) % 240
  let raw := rawWindow width t src
  decide (0 < width) &&
  decide (src.length = width) &&
  decide (dst.length = width) &&
  src.all (fun x => decide (x ≤ 18)) &&
  dst.all (fun x => decide (x ≤ 18)) &&
  decide ((norm src (leftLow t (cut t))).2 = scalarCarry t) &&
  decide ((norm src.reverse (scalarCarry t)).2 = leftHigh t (cut t)) &&
  (if advance t = 1 then
     decide (raw.getD 0 0 = (leftRow nt).getD (cut t % 20) 0) &&
     decide (raw.drop 1 = dst)
   else
     decide (raw.take width = dst) &&
     decide (raw.getD width 0 = scalar nt))

def capsB (width : Nat) (rows : List (List Nat)) : Bool :=
  decide (rows.length = 240) &&
  (List.range 240).all fun t =>
    edgeB width t (rows.getD t []) (rows.getD ((t + 1) % 240) [])

/-- The outstanding finite construction, including the actual 239-to-0 edge. -/
def Construction : Prop :=
  ∃ width rows, 23 ≤ width ∧ capsB width rows = true

/-- Exact fold geometry for the fixed scalar stock used in this target.
This proves the scope connection to prior depth censuses, not their outcomes. -/
theorem fixed_stock_half_length (A J : List Nat) (L s : Nat)
    (hL : L = 1 ∨ L = 2) :
    ((A ++ J ++ List.replicate L s ++ J.reverse ++ A.reverse).length + 1) / 2 =
      A.length + J.length + 1 := by
  simp only [List.length_append, List.length_replicate, List.length_reverse]
  rcases hL with rfl | rfl <;> omega

theorem fixed_stock_front_depth (A J : List Nat) (L s front : Nat)
    (hL : L = 1 ∨ L = 2) (hfront : A.length ≤ front) :
    ((A ++ J ++ List.replicate L s ++ J.reverse ++ A.reverse).length + 1) / 2 -
      front ≤ J.length + 1 := by
  rw [fixed_stock_half_length A J L s hL]
  omega

#print axioms capsB
#print axioms fixed_stock_half_length
#print axioms fixed_stock_front_depth
end W20ScalarT240
