import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! Exact local Rules countermodel for the saved Query17 twelve-row W prefix.
All 226 assigned cells below are copied from the sole saved finite-stencil result.
Unassigned displayed cells and every coordinate outside rows0..11/depths0..7
are zero. The target row11 inlet remains absent from the observed predicate.
No cyclic closing is imposed. This is a local Rules model, not a physical
Fields construction, retained-graph realization, visible-return theorem, or P196 conclusion. -/
namespace UniformSixRelaxationProbe.Query17FourSixNineRulesCountermodel

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def aTable : List (List Nat) :=
[
  [0, 4, 2, 9, 12, 0, 1, 0],
  [0, 6, 12, 2, 3, 1, 1, 0],
  [0, 14, 4, 5, 6, 2, 2, 7],
  [0, 9, 9, 11, 8, 4, 9, 0],
  [0, 0, 0, 3, 17, 9, 9, 8],
  [0, 0, 3, 11, 8, 0, 9, 0],
  [0, 0, 7, 2, 17, 1, 9, 0],
  [0, 7, 9, 10, 9, 10, 9, 0],
  [0, 15, 9, 1, 0, 1, 9, 0],
  [0, 5, 11, 1, 1, 10, 9, 0],
  [0, 11, 2, 3, 3, 0, 9, 0],
  [0, 4, 5, 6, 3, 9, 9, 0]
]

private def lTable : List (List Nat) :=
[
  [0, 0, 1, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 1, 1, 0],
  [0, 0, 0, 1, 1, 1, 1, 0],
  [0, 0, 1, 0, 0, 1, 1, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0]
]

private def hTable : List (List Nat) :=
[
  [0, 0, 0, 0, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 1, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 1, 1, 1, 0],
  [0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 1, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0]
]

/-- The literal coefficient table, extended by zero beyond its finite rectangle. -/
def A (i d : Nat) : Nat :=
  if i < 12 ∧ d < 8 then (aTable.getD i []).getD d 0 else 0

/-- The literal low-port table, with the same explicit zero extension. -/
def L (i d : Nat) : Nat :=
  if i < 12 ∧ d < 8 then (lTable.getD i []).getD d 0 else 0

/-- The literal high-port table, including the saved free depth0 ports. -/
def H (i d : Nat) : Nat :=
  if i < 12 ∧ d < 8 then (hTable.getD i []).getD d 0 else 0

def newValues (a : Nat → Nat → Nat) : Prop :=
  a 0 1=4 ∧ a 1 1=6 ∧ a 2 1=14 ∧ a 3 1=9 ∧
  a 4 1=0 ∧ a 5 1=0 ∧ a 6 1=0 ∧ a 7 1=7 ∧
  a 8 1=15 ∧ a 9 1=5 ∧ a 10 1=11 ∧ a 11 1=4

def newInlets (l : Nat → Nat → Nat) : Prop :=
  l 0 1=0 ∧ l 1 1=1 ∧ l 2 1=0 ∧ l 3 1=1 ∧
  l 4 1=0 ∧ l 5 1=0 ∧ l 6 1=0 ∧ l 7 1=1 ∧
  l 8 1=0 ∧ l 9 1=1 ∧ l 10 1=0

/-- Closed finite checks; each proposition is checked by the Lean kernel.
No search trace, external solver result, or new axiom is used in these proofs. -/
private theorem checked_bounds :
    ∀ i : Fin 11, ∀ d : Fin 8,
      A i.val d.val≤18 ∧ L i.val d.val≤1 ∧ H i.val d.val≤1 := by
  decide +kernel

private theorem checked_low :
    ∀ i : Fin 11, ∀ d : Fin 6, 1≤d.val →
      L i.val d.val=(A i.val (d.val+1)+L i.val (d.val+1))/10 := by
  decide +kernel

private theorem checked_high :
    ∀ i : Fin 11, ∀ d : Fin 7, 1≤d.val →
      H i.val d.val=(A i.val d.val+H i.val (d.val-1))/10 := by
  decide +kernel

private theorem checked_even :
    ∀ i : Fin 11, i.val%2=0 → ∀ d : Fin 7, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val (d.val+1)+H i.val d.val)%10 := by
  decide +kernel

private theorem checked_odd :
    ∀ i : Fin 10, i.val%2=1 → ∀ d : Fin 7, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val d.val+H i.val (d.val-1))%10 := by
  decide +kernel

/-- The finite literal and its zero extension satisfy the complete original Rules,
including the source bounds at every natural depth. -/
theorem saved_rules : EvenSeventeenTwelveLowOneTurn.Rules A L H := by
  refine { bounds := ?_, low := ?_, high := ?_, even := ?_, odd := ?_ }
  · intro i hi d
    by_cases hd : d<8
    · exact checked_bounds (⟨i,by omega⟩ : Fin 11) (⟨d,hd⟩ : Fin 8)
    · simp [A,L,H,hd]
  · intro i hi d hd1 hd5
    exact checked_low (⟨i,by omega⟩ : Fin 11) (⟨d,by omega⟩ : Fin 6) hd1
  · intro i hi d hd1 hd6
    exact checked_high (⟨i,by omega⟩ : Fin 11) (⟨d,by omega⟩ : Fin 7) hd1
  · intro i hi he d hd1 hd6
    exact checked_even (⟨i,by omega⟩ : Fin 11) he
      (⟨d,by omega⟩ : Fin 7) hd1
  · intro i hi ho d hd1 hd6
    exact checked_odd (⟨i,by omega⟩ : Fin 10) ho
      (⟨d,by omega⟩ : Fin 7) hd1

theorem saved_observations : newValues A ∧ newInlets L := by
  unfold newValues newInlets
  decide +kernel

/-- A genuine Rules countermodel for this proposed twelve-row exclusion. -/
theorem exists_rules_countermodel :
    ∃ a l h : Nat → Nat → Nat,
      EvenSeventeenTwelveLowOneTurn.Rules a l h ∧ newValues a ∧ newInlets l := by
  exact ⟨A,L,H,saved_rules,saved_observations.1,saved_observations.2⟩

/-- These local premises alone cannot imply a contradiction. -/
theorem not_rules_exclusion :
    ¬ (∀ a l h : Nat → Nat → Nat,
      EvenSeventeenTwelveLowOneTurn.Rules a l h → newValues a → newInlets l → False) := by
  intro excluded
  exact excluded A L H saved_rules saved_observations.1 saved_observations.2

#print axioms UniformSixRelaxationProbe.Query17FourSixNineRulesCountermodel.saved_rules
#print axioms UniformSixRelaxationProbe.Query17FourSixNineRulesCountermodel.saved_observations
#print axioms UniformSixRelaxationProbe.Query17FourSixNineRulesCountermodel.exists_rules_countermodel
#print axioms UniformSixRelaxationProbe.Query17FourSixNineRulesCountermodel.not_rules_exclusion

end UniformSixRelaxationProbe.Query17FourSixNineRulesCountermodel
