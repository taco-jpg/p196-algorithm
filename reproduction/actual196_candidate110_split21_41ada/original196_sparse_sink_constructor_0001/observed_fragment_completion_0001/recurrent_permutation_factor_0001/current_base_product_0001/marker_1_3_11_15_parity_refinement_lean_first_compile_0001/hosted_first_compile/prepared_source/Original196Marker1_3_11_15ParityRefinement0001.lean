import P196.FoldedDFAMonitor.SparseSafetySink0001

/- Candidate-coordinate facts for marker symbols {1, 3, 11, 15}.
   This source states no closure, safety, Sink-certificate or P196 conclusion. -/
namespace Agent104.DFASafety.Original196Marker1_3_11_15ParityRefinement0001

universe u

def liftStep {α : Type u} (step : α → Nat → α)
    (x : α × Bool) (letter : Nat) : α × Bool :=
  (step x.1 letter, if letter = 1 ∨ letter = 3 ∨ letter = 11 ∨ letter = 15 then !x.2 else x.2)

def liftRun {α : Type u} (step : α → Nat → α)
    (x : α × Bool) (word : List Nat) : α × Bool :=
  word.foldl (liftStep step) x

theorem projection {α : Type u} (step : α → Nat → α)
    (x : α × Bool) (word : List Nat) :
    (liftRun step x word).1 = word.foldl step x.1 := by
  induction word generalizing x with
  | nil => rfl
  | cons letter tail ih =>
      change (liftRun step (liftStep step x letter) tail).1 =
        tail.foldl step (step x.1 letter)
      exact ih (liftStep step x letter)

theorem old_first_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, false) [5, 10, 7, 4] ≠
      liftRun step (q, false) [7, 1, 13] := by
  intro h
  have bitEquality := congrArg Prod.snd h
  change false = true at bitEquality
  cases bitEquality

/-- The six closed separation targets hold for every base transition function.
The base projection is unchanged; no result for fresh Horn or safety saturation
is assumed by any statement below. -/
theorem old_second_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, false) [14, 3, 7] ≠
      liftRun step (q, false) [5, 17, 5] := by
  intro h
  have bitEquality := congrArg Prod.snd h
  change true = false at bitEquality
  cases bitEquality

theorem old_third_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, false) [11, 14, 11] ≠
      liftRun step (q, false) [11, 11, 0, 11] := by
  intro h
  have bitEquality := congrArg Prod.snd h
  change false = true at bitEquality
  cases bitEquality

theorem new_first_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, false) [5, 10, 7, 4] ≠
      liftRun step (q, false) [8, 1, 12] := by
  intro h
  have bitEquality := congrArg Prod.snd h
  change false = true at bitEquality
  cases bitEquality

theorem new_second_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, false) [16, 3, 5] ≠
      liftRun step (q, false) [5, 17, 9] := by
  intro h
  have bitEquality := congrArg Prod.snd h
  change true = false at bitEquality
  cases bitEquality

theorem new_third_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, false) [11, 15, 0] ≠
      liftRun step (q, false) [11, 0, 0, 0] := by
  intro h
  have bitEquality := congrArg Prod.snd h
  change false = true at bitEquality
  cases bitEquality

#print axioms projection
#print axioms old_first_alias_separated
#print axioms old_second_alias_separated
#print axioms old_third_alias_separated
#print axioms new_first_alias_separated
#print axioms new_second_alias_separated
#print axioms new_third_alias_separated
end Agent104.DFASafety.Original196Marker1_3_11_15ParityRefinement0001
