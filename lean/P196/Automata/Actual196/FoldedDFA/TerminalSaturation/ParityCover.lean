import Init

/-! Relabeling the parity copies at each state preserves the folded
transition behavior. This justifies fixing the chosen tree-edge bits to
zero in a search over covers. The statement concerns arbitrary transition
tables and carries no claim about existence of a certificate. -/

namespace Fusion196.TerminalSaturation.ParityCover

set_option autoImplicit false

def walk {Q : Type} (step : Q → Nat → Q) (bit : Q → Nat → Bool) :
    Q → Bool → List Nat → Q × Bool
  | q, tag, [] => (q, tag)
  | q, tag, x :: xs => walk step bit (step q x) (tag ^^ bit q x) xs

def relabel {Q : Type} (step : Q → Nat → Q) (bit : Q → Nat → Bool)
    (swap : Q → Bool) (q : Q) (x : Nat) : Bool :=
  (swap q ^^ bit q x) ^^ swap (step q x)

private theorem toggle_transport (u v a b : Bool) :
    Bool.xor (Bool.xor a u) (Bool.xor (Bool.xor u b) v) =
      Bool.xor (Bool.xor a b) v := by
  cases u <;> cases v <;> cases a <;> cases b <;> rfl

/-- Swap the parity labels at the initial state and at the reached state.
The terminal state itself is preserved. -/
theorem walk_relabel {Q : Type}
    (step : Q → Nat → Q) (bit : Q → Nat → Bool) (swap : Q → Bool)
    (q : Q) (tag : Bool) (xs : List Nat) :
    walk step (relabel step bit swap) q (tag ^^ swap q) xs =
      let target := walk step bit q tag xs
      (target.1, target.2 ^^ swap target.1) := by
  induction xs generalizing q tag with
  | nil => rfl
  | cons x xs ih =>
    simp only [walk, relabel]
    rw [toggle_transport]
    exact ih _ _

/-- Label each child copy so that the designated edge has voltage zero. -/
theorem tree_edge_zero {Q : Type}
    (step : Q → Nat → Q) (bit : Q → Nat → Bool) (swap : Q → Bool)
    (q : Q) (x : Nat) (h : swap (step q x) = (swap q ^^ bit q x)) :
    relabel step bit swap q x = false := by
  simp only [relabel, h, Bool.xor_self]

#print axioms walk_relabel
#print axioms tree_edge_zero
end Fusion196.TerminalSaturation.ParityCover
