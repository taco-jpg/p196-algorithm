import P196.FoldedCarryTransducer.Definitions

/-! Source-only draft. No local Lean 4.19.0 executable was available.
Arbitrary finite motifs are pumped at an exact full state of the original
folded carry transducer. This does not assert a concrete growing macro. -/
namespace P196.MotifPump
open Agent107.FoldedTransducer

inductive Segment : State → List Nat → List Nat → State → Prop where
  | nil (s : State) : Segment s [] [] s
  | cons {s t u : State} {q : Nat} {xs ys : List Nat}
      (edge : Transition s q t) (rest : Segment t xs ys u) :
      Segment s (q :: xs) (emit s q t.high :: ys) u

/-- Concatenate genuine paths without changing either port. -/
theorem Segment.comp {s t : State} {xs ys : List Nat}
    (h : Segment s xs ys t) : ∀ {u : State} {zs ws : List Nat},
    Segment t zs ws u → Segment s (xs ++ zs) (ys ++ ws) u := by
  induction h with
  | nil => intro u zs ws h; exact h
  | cons edge rest ih =>
    intro u zs ws h
    exact Segment.cons edge (ih h)

def power {α : Type} (B : List α) : Nat → List α
  | 0 => []
  | n + 1 => B ++ power B n

/-- A full-state loop can be repeated at any exponent. -/
theorem loop_power {s : State} {B C : List Nat}
    (h : Segment s B C s) (n : Nat) : Segment s (power B n) (power C n) s := by
  induction n with
  | zero => exact Segment.nil s
  | succ n ih => exact h.comp ih

/-- One exact insertion identity transports every exponent. -/
theorem commute_power {α : Type} {B X C : List α}
    (h : B ++ X = X ++ C) (n : Nat) : power B n ++ X = X ++ power C n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    change (B ++ power B n) ++ X = X ++ (C ++ power C n)
    calc
      (B ++ power B n) ++ X = B ++ (power B n ++ X) := List.append_assoc _ _ _
      _ = B ++ (X ++ power C n) := by rw [ih]
      _ = (B ++ X) ++ power C n := (List.append_assoc _ _ _).symm
      _ = (X ++ C) ++ power C n := by rw [h]
      _ = X ++ (C ++ power C n) := List.append_assoc _ _ _

/-- The original terminal test and the original extra/center output survive
    insertion at an exact full-state loop, not merely at a digit match. -/
theorem pump_complete {h : Nat} {s t : State}
    {A B C A' B' C' : List Nat} {z : Option Nat}
    (hstart : h ≤ 1) (pre : Segment (initial h) A A' s)
    (loop : Segment s B B' s) (post : Segment s C C' t)
    (hterm : Terminal t z) (k : Nat) :
    h ≤ 1 ∧ Segment (initial h) (A ++ power B k ++ C)
      (A' ++ power B' k ++ C') t ∧ Terminal t z := by
  exact ⟨hstart, (pre.comp (loop_power loop k)).comp post, hterm⟩

#print axioms Segment.comp
#print axioms loop_power
#print axioms commute_power
#print axioms pump_complete
end P196.MotifPump
