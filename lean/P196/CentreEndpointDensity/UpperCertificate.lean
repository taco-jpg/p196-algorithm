import Std

/-! Lean conversion of the attributed PRO-R02-d-ce3c four-state invariant.
The arithmetic below is specifically decimal and specifically clock 0001. -/
namespace CentreEndpointDensity.UpperCore

structure Label where
  low : Nat
  high : Nat
  lag : Nat
  deriving DecidableEq, Repr

abbrev Entry := Nat × Label × Nat

def graph : List Entry :=
  [(0,⟨1,4,0⟩,0),(0,⟨1,4,1⟩,1),(0,⟨5,4,2⟩,2),(0,⟨5,4,3⟩,3),
   (0,⟨9,4,0⟩,1),(0,⟨13,4,1⟩,2),(0,⟨13,4,2⟩,3),
   (1,⟨3,12,3⟩,2),(1,⟨3,12,4⟩,3),(1,⟨5,12,1⟩,0),(1,⟨5,12,2⟩,1),
   (1,⟨11,12,2⟩,2),(1,⟨11,12,3⟩,3),(1,⟨13,12,0⟩,0),(1,⟨13,12,1⟩,1),
   (2,⟨0,2,0⟩,0),(2,⟨0,2,1⟩,1),(2,⟨4,2,2⟩,2),(2,⟨4,2,3⟩,3),
   (2,⟨8,2,0⟩,1),(2,⟨12,2,1⟩,2),(2,⟨12,2,2⟩,3),
   (3,⟨2,10,3⟩,2),(3,⟨2,10,4⟩,3),(3,⟨4,10,1⟩,0),(3,⟨4,10,2⟩,1),
   (3,⟨10,10,2⟩,2),(3,⟨10,10,3⟩,3),(3,⟨12,10,0⟩,0),(3,⟨12,10,1⟩,1)]

def Allowed (u : Nat) (s : Label) (v : Nat) : Prop := (u,s,v) ∈ graph
instance (u : Nat) (s : Label) (v : Nat) : Decidable (Allowed u s v) :=
  inferInstanceAs (Decidable ((u,s,v) ∈ graph))

def bit (mask t : Nat) : Nat := mask / 2^t % 2

/-- Exact four-step arithmetic, with three nonoverflows followed by overflow.
The high carry entering from the child is supplied by `C`. -/
def block (x L C Y : Nat) : Label × Label × Nat :=
  let x1 := (x + bit L 0)%10 + (x + bit C 0)%10
  let x2 := (x1 + bit L 1)%10 + (x1 + bit C 1)%10
  let x3 := (x2 + bit L 2)%10 + (x2 + bit C 2)%10
  let x4 := (x3 + bit L 3)%10 + Y
  let A := (x + bit L 0)/10 + 2*((x1 + bit L 1)/10) +
    4*((x2 + bit L 2)/10) + 8*((x3 + bit L 3)/10)
  let H := (x + bit C 0)/10 + 2*((x1 + bit C 1)/10) +
    4*((x2 + bit C 2)/10) + 8*((x3 + bit C 3)/10)
  (⟨A,C,(x3 + bit C 3)%10⟩,⟨L,H,Y⟩,x4)

/-- A bounded integer potential for the complete 76-vertex inverse product. -/
def rank (q x : Nat) : Nat :=
  match q with
  | 0 => if x ≤ 10 then 3 else 0
  | 1 => if x = 0 then 3 else if x ≤ 11 then 4 else 0
  | 2 => if x = 2 ∨ x = 3 then 1 else if 1 ≤ x ∧ x ≤ 12 then 2 else 0
  | 3 => if x = 5 ∨ x = 6 then 1 else if 2 ≤ x ∧ x ≤ 13 then 2 else 0
  | _ => 0

def decode (q x : Nat) : Nat := if q = 2 then x - 2 else x - 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_inverse_base :
    ∀ e ∈ graph, ∀ x ∈ List.range 19, ∀ L ∈ List.range 16,
      let z := block x L e.2.1.high 0
      z.1 = e.2.1 →
      ∀ Y ∈ List.range 10,
      rank e.1 x ≤ rank e.2.2 (z.2.2 + Y) ∧
        (rank e.1 x = rank e.2.2 (z.2.2 + Y) →
          Allowed (decode e.1 x) ⟨L,z.2.1.high,Y⟩ (decode e.2.2 (z.2.2 + Y))) := by
  decide

end CentreEndpointDensity.UpperCore
