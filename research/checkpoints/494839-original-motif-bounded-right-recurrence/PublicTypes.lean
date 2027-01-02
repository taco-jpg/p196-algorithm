import P196.OriginalMotifBoundedRightRecurrence

open P196.OriginalMotifCertificate
open P196.OriginalMotifBoundedRightRecurrence

set_option autoImplicit false
set_option Elab.async false

example (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (B : Nat) (hRight : ∀ j : Nat, (f j).right.length ≤ B)
    (T : Nat) :
    ∃ a p : Nat, T ≤ a ∧ 0 < p ∧ f (a+p) = f a :=
  bounded_right_path_return f e B hRight T

example (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (B : Nat) (hRight : ∀ j : Nat, (f j).right.length ≤ B)
    (T : Nat) :
    ∃ a p : Nat, T ≤ a ∧ 0 < p ∧
      let g : Nat → Frame := fun j => f (a+j)
      let v : ∀ j, j < p → MotifEdge (g j) (g (j+1)) :=
        fun j _ => e (a+j)
      g p = g 0 ∧
      ((g 0).motif = [6] ∨ (g 0).motif = [12]) ∧
      (∀ j (hj : j < p), v j hj = e (a+j)) :=
  infinite_scalar_bounded_right_full_return f e hinitial B hRight T


example (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (B : Nat)
    (hVisits : ∀ T : Nat, ∃ j : Nat,
      T ≤ j ∧ (f j).right.length ≤ B)
    (T : Nat) :
    ∃ a p : Nat, T ≤ a ∧ 0 < p ∧ f (a+p) = f a :=
  cofinal_bounded_right_path_return f e B hVisits T

#print axioms P196.OriginalMotifBoundedRightRecurrence.bounded_right_path_return
#print axioms P196.OriginalMotifBoundedRightRecurrence.infinite_scalar_bounded_right_full_return
#print axioms P196.OriginalMotifBoundedRightRecurrence.cofinal_bounded_right_path_return
