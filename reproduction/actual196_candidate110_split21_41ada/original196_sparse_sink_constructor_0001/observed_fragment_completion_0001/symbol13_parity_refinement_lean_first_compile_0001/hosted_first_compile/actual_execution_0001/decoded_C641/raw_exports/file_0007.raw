import P196.FoldedDFAMonitor.SparseSafetySink0001

/- Generic facts for the concrete symbol13 refinement. -/
namespace Agent104.DFASafety.Original196Symbol13ParityRefinement0001

universe u

def oldStep {α : Type u} (A B : α → α) (q : α) (letter : Nat) : α :=
  if letter = 1 ∨ letter = 10 then A q
  else if letter = 4 ∨ letter = 6 ∨ letter = 12 ∨ letter = 13 then B q
  else q

def oldRun {α : Type u} (A B : α → α) (q : α) (word : List Nat) : α :=
  word.foldl (oldStep A B) q

def partitionAliases {α : Type u} (A B : α → α) (q : α) : Prop :=
  oldRun A B q [5, 10, 7, 4] = oldRun A B q [7, 1, 13] ∧
  oldRun A B q [14, 3, 7] = oldRun A B q [5, 17, 5] ∧
  oldRun A B q [11, 14, 11] = oldRun A B q [11, 11, 0, 11]

private theorem same_partition_aliases {α : Type u} (A B : α → α) (q : α) :
    partitionAliases A B q := by
  exact ⟨rfl, rfl, rfl⟩

def liftStep {α : Type u} (step : α → Nat → α)
    (x : α × Bool) (letter : Nat) : α × Bool :=
  (step x.1 letter, if letter = 13 then !x.2 else x.2)

def liftRun {α : Type u} (step : α → Nat → α)
    (x : α × Bool) (word : List Nat) : α × Bool :=
  word.foldl (liftStep step) x

private theorem lift_projection {α : Type u} (step : α → Nat → α)
    (x : α × Bool) (word : List Nat) :
    (liftRun step x word).1 = word.foldl step x.1 := by
  induction word generalizing x with
  | nil => rfl
  | cons letter tail ih =>
      change (liftRun step (liftStep step x letter) tail).1 =
        tail.foldl step (step x.1 letter)
      exact ih (liftStep step x letter)

private theorem first_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, false) [5, 10, 7, 4] ≠
      liftRun step (q, false) [7, 1, 13] := by
  intro h
  have bitEquality := congrArg Prod.snd h
  change false = true at bitEquality
  cases bitEquality

/-- All three old aliases survive every choice of phase set and A/B maps
with the unchanged letter partition. The symbol13 bit preserves the entire
old transition system by projection and separates the earliest witness pair.
No closure, safety or P196 conclusion is inferred. -/
theorem symbol13_facts {α : Type u}
    (A B : α → α) (step : α → Nat → α) (q : α) :
    partitionAliases A B q ∧
    (∀ (x : α × Bool) (word : List Nat),
      (liftRun step x word).1 = word.foldl step x.1) ∧
    liftRun step (q, false) [5, 10, 7, 4] ≠
      liftRun step (q, false) [7, 1, 13] := by
  exact ⟨same_partition_aliases A B q,
    fun x word => lift_projection step x word,
    first_alias_separated step q⟩


def dualStep {α : Type u} (step : α → Nat → α)
    (x : α × Bool) (letter : Nat) : α × Bool :=
  (step x.1 letter,
    if letter = 13 ∨ letter = 14 then !x.2 else x.2)

def dualRun {α : Type u} (step : α → Nat → α)
    (x : α × Bool) (word : List Nat) : α × Bool :=
  word.foldl (dualStep step) x

private theorem dual_projection {α : Type u} (step : α → Nat → α)
    (x : α × Bool) (word : List Nat) :
    (dualRun step x word).1 = word.foldl step x.1 := by
  induction word generalizing x with
  | nil => rfl
  | cons letter tail ih =>
      change (dualRun step (dualStep step x letter) tail).1 =
        tail.foldl step (step x.1 letter)
      exact ih (dualStep step x letter)

private theorem dual_separations {α : Type u}
    (step : α → Nat → α) (q : α) :
    dualRun step (q, false) [5, 10, 7, 4] ≠
      dualRun step (q, false) [7, 1, 13] ∧
    dualRun step (q, false) [14, 3, 7] ≠
      dualRun step (q, false) [5, 17, 5] ∧
    dualRun step (q, false) [11, 14, 11] ≠
      dualRun step (q, false) [11, 11, 0, 11] := by
  constructor
  · intro h
    have bitEquality := congrArg Prod.snd h
    change false = true at bitEquality
    cases bitEquality
  · constructor
    · intro h
      have bitEquality := congrArg Prod.snd h
      change true = false at bitEquality
      cases bitEquality
    · intro h
      have bitEquality := congrArg Prod.snd h
      change true = false at bitEquality
      cases bitEquality

/-- The two-letter bit costs the same factor of two and separates all three
actual witness pairs, while retaining the old system as a projection.
The earlier single-letter result is included in the same audited endpoint. -/
theorem refinement_facts {α : Type u}
    (A B : α → α) (step : α → Nat → α) (q : α) :
    (partitionAliases A B q ∧
      (∀ (x : α × Bool) (word : List Nat),
        (liftRun step x word).1 = word.foldl step x.1) ∧
      liftRun step (q, false) [5, 10, 7, 4] ≠
        liftRun step (q, false) [7, 1, 13]) ∧
    (∀ (x : α × Bool) (word : List Nat),
      (dualRun step x word).1 = word.foldl step x.1) ∧
    (dualRun step (q, false) [5, 10, 7, 4] ≠
       dualRun step (q, false) [7, 1, 13] ∧
     dualRun step (q, false) [14, 3, 7] ≠
       dualRun step (q, false) [5, 17, 5] ∧
     dualRun step (q, false) [11, 14, 11] ≠
       dualRun step (q, false) [11, 11, 0, 11]) := by
  exact ⟨symbol13_facts A B step q,
    fun x word => dual_projection step x word,
    dual_separations step q⟩

#print axioms refinement_facts
end Agent104.DFASafety.Original196Symbol13ParityRefinement0001
