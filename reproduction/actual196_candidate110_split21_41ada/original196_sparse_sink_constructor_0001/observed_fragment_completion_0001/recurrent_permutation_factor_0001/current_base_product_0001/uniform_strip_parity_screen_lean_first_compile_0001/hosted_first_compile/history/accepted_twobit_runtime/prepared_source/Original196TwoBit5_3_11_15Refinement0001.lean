import P196.FoldedDFAMonitor.SparseSafetySink0001

/- Candidate-coordinate facts: bit A toggles on {5}; bit B on {3, 11, 15}.
   This specializes the existing finite parity-cover method to six saved pairs
   and the complete firstInput family. It states no closure, safety, certificate
   existence, unbounded-state obstruction, or P196 conclusion. -/
namespace Agent104.DFASafety.Original196TwoBit5_3_11_15Refinement0001

universe u

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def liftStep {α : Type u} (step : α → Nat → α)
    (x : α × (Bool × Bool)) (letter : Nat) : α × (Bool × Bool) :=
  (step x.1 letter,
    (if letter = 5 then !x.2.1 else x.2.1,
     if letter = 3 ∨ letter = 11 ∨ letter = 15 then !x.2.2 else x.2.2))

def liftRun {α : Type u} (step : α → Nat → α)
    (x : α × (Bool × Bool)) (word : List Nat) : α × (Bool × Bool) :=
  word.foldl (liftStep step) x

theorem projection {α : Type u} (step : α → Nat → α)
    (x : α × (Bool × Bool)) (word : List Nat) :
    (liftRun step x word).1 = word.foldl step x.1 := by
  induction word generalizing x with
  | nil => rfl
  | cons letter tail ih =>
      change (liftRun step (liftStep step x letter) tail).1 =
        tail.foldl step (step x.1 letter)
      exact ih (liftStep step x letter)

theorem old_first_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [7, 1, 13] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.1) h
  change true = false at bitEquality
  cases bitEquality

/-- The six closed separation targets hold for every base transition function.
The base projection is unchanged; no result for fresh Horn or safety saturation
is assumed by any statement below. -/
theorem old_second_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [14, 3, 7] ≠
      liftRun step (q, (false, false)) [5, 17, 5] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change true = false at bitEquality
  cases bitEquality

theorem old_third_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [11, 14, 11] ≠
      liftRun step (q, (false, false)) [11, 11, 0, 11] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change false = true at bitEquality
  cases bitEquality

theorem new_first_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [8, 1, 12] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.1) h
  change true = false at bitEquality
  cases bitEquality

theorem new_second_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [16, 3, 5] ≠
      liftRun step (q, (false, false)) [5, 17, 9] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change true = false at bitEquality
  cases bitEquality

theorem new_third_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [11, 15, 0] ≠
      liftRun step (q, (false, false)) [11, 0, 0, 0] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change false = true at bitEquality
  cases bitEquality

/-- This is the same block recurrence as the accepted pumped-clause source. -/
def blocks (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => blocks xs n ++ xs

def firstInput (n : Nat) : List Nat :=
  [7, 1] ++ blocks [13, 7, 1] n ++ [13]

private theorem first_blocks_preserve_bitA {α : Type u}
    (step : α → Nat → α) (n : Nat) (x : α × (Bool × Bool)) :
    (liftRun step x (blocks [13, 7, 1] n)).2.1 = x.2.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      change ((blocks [13, 7, 1] n ++ [13, 7, 1]).foldl (liftStep step) x).2.1 = x.2.1
      rw [List.foldl_append]
      change (liftRun step x (blocks [13, 7, 1] n)).2.1 = x.2.1
      exact ih x

theorem firstInput_bitA {α : Type u}
    (step : α → Nat → α) (q : α) (a b : Bool) (n : Nat) :
    (liftRun step (q, (a, b)) (firstInput n)).2.1 = a := by
  simp only [firstInput, liftRun, List.foldl_append]
  change (liftRun step
    (liftStep step (liftStep step (q, (a, b)) 7) 1)
    (blocks [13, 7, 1] n)).2.1 = a
  exact first_blocks_preserve_bitA step n _

/-- Every member of the current first-input family has no symbol 5,
while W has one. The conclusion holds for arbitrary base transitions. -/
theorem first_family_separated {α : Type u}
    (step : α → Nat → α) (q : α) (n : Nat) :
    liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) (firstInput n) := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.1) h
  change true = (liftRun step (q, (false, false)) (firstInput n)).2.1 at bitEquality
  rw [firstInput_bitA step q false false n] at bitEquality
  cases bitEquality

/-- One audit endpoint covers all-word base projection, all six literal
separations, and the quantified first-family separation. It supplies
coordinate distinctions only; arbitrary accepting labels are unconstrained. -/
theorem refinement_facts {α : Type u} (step : α → Nat → α) (q : α) :
    (∀ (x : α × (Bool × Bool)) (word : List Nat),
      (liftRun step x word).1 = word.foldl step x.1) ∧
    (liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [7, 1, 13]) ∧
    (liftRun step (q, (false, false)) [14, 3, 7] ≠
      liftRun step (q, (false, false)) [5, 17, 5]) ∧
    (liftRun step (q, (false, false)) [11, 14, 11] ≠
      liftRun step (q, (false, false)) [11, 11, 0, 11]) ∧
    (liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [8, 1, 12]) ∧
    (liftRun step (q, (false, false)) [16, 3, 5] ≠
      liftRun step (q, (false, false)) [5, 17, 9]) ∧
    (liftRun step (q, (false, false)) [11, 15, 0] ≠
      liftRun step (q, (false, false)) [11, 0, 0, 0]) ∧
    (∀ n : Nat, liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) (firstInput n)) :=
  ⟨projection step, old_first_alias_separated step q,
   old_second_alias_separated step q, old_third_alias_separated step q,
   new_first_alias_separated step q, new_second_alias_separated step q,
   new_third_alias_separated step q, first_family_separated step q⟩

#print axioms refinement_facts
end Agent104.DFASafety.Original196TwoBit5_3_11_15Refinement0001
