import P196.UniformSixRelaxationProbe.EvenFourSixEighteenRules

/-! The exact saved eighteen-row assignment with low port6 equal to1.
All346 assigned cells are copied from the sole saved finite-stencil result.
The displayed rectangle has rows0..17 and depths0..7; its unassigned cells,
and every coordinate outside it, are zero. The terminal row17 ports are not
observed, and no cyclic closing equation is imposed. This is a model of
the stated local Rules, with no physical Fields or retained-graph claim. -/
namespace UniformSixRelaxationProbe.EvenFourSixEighteenLowSixOneCountermodel

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def aTable : List (List Nat) :=
[
  [0, 4, 2, 9, 12, 10, 9, 9],
  [0, 6, 12, 2, 4, 0, 9, 0],
  [0, 14, 4, 5, 8, 1, 9, 5],
  [0, 9, 9, 13, 9, 10, 14, 0],
  [0, 0, 0, 8, 0, 2, 9, 2],
  [0, 0, 8, 8, 2, 12, 2, 0],
  [0, 0, 16, 16, 5, 4, 5, 1],
  [0, 7, 14, 12, 9, 9, 6, 0],
  [0, 15, 9, 5, 9, 9, 14, 4],
  [0, 5, 15, 15, 9, 4, 9, 0],
  [0, 11, 11, 11, 9, 10, 9, 0],
  [0, 4, 4, 2, 1, 0, 10, 0],
  [0, 8, 8, 4, 2, 1, 0, 9],
  [0, 16, 12, 6, 3, 1, 10, 0],
  [0, 14, 5, 13, 6, 3, 0, 0],
  [0, 10, 9, 10, 9, 3, 0, 0],
  [0, 2, 0, 1, 9, 7, 0, 0],
  [0, 2, 1, 10, 16, 7, 0, 0]
]

private def lTable : List (List Nat) :=
[
  [0, 0, 1, 1, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 1, 0],
  [0, 0, 0, 1, 1, 1, 0, 0],
  [0, 1, 1, 0, 0, 1, 1, 0],
  [0, 1, 1, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 1, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0]
]

private def hTable : List (List Nat) :=
[
  [0, 0, 0, 0, 1, 1, 1, 0],
  [1, 0, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 1, 1, 1, 1, 0, 0],
  [0, 1, 1, 0, 0, 0, 1, 0],
  [0, 0, 1, 1, 1, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 0, 0, 0, 1, 0],
  [0, 1, 0, 1, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0]
]

/-- The saved coefficient table, extended by zero outside its rectangle. -/
def A (i d : Nat) : Nat :=
  if i < 18 ∧ d < 8 then (aTable.getD i []).getD d 0 else 0

/-- The saved low-port table, with the same explicit zero extension. -/
def L (i d : Nat) : Nat :=
  if i < 18 ∧ d < 8 then (lTable.getD i []).getD d 0 else 0

/-- The saved high-port table, including the original free depth0 ports. -/
def H (i d : Nat) : Nat :=
  if i < 18 ∧ d < 8 then (hTable.getD i []).getD d 0 else 0

private theorem checked_bounds :
    ∀ i : Fin 17, ∀ d : Fin 8,
      A i.val d.val≤18 ∧ L i.val d.val≤1 ∧ H i.val d.val≤1 := by
  decide +kernel

private theorem checked_low :
    ∀ i : Fin 17, ∀ d : Fin 6, 1≤d.val →
      L i.val d.val=(A i.val (d.val+1)+L i.val (d.val+1))/10 := by
  decide +kernel

private theorem checked_high :
    ∀ i : Fin 17, ∀ d : Fin 7, 1≤d.val →
      H i.val d.val=(A i.val d.val+H i.val (d.val-1))/10 := by
  decide +kernel

private theorem checked_even :
    ∀ i : Fin 17, i.val%2=0 → ∀ d : Fin 7, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val (d.val+1)+H i.val d.val)%10 := by
  decide +kernel

private theorem checked_odd :
    ∀ i : Fin 16, i.val%2=1 → ∀ d : Fin 7, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val d.val+H i.val (d.val-1))%10 := by
  decide +kernel

/-- The literal and its zero extension satisfy the exact eighteen-row Rules,
including source bounds at every natural depth. -/
theorem saved_rules : EvenFourSixEighteenTurn.Rules A L H := by
  refine { bounds := ?_, low := ?_, high := ?_, even := ?_, odd := ?_ }
  · intro i hi d
    by_cases hd : d<8
    · exact checked_bounds (⟨i,by omega⟩ : Fin 17) (⟨d,hd⟩ : Fin 8)
    · simp [A,L,H,hd]
  · intro i hi d hd1 hd5
    exact checked_low (⟨i,by omega⟩ : Fin 17) (⟨d,by omega⟩ : Fin 6) hd1
  · intro i hi d hd1 hd6
    exact checked_high (⟨i,by omega⟩ : Fin 17) (⟨d,by omega⟩ : Fin 7) hd1
  · intro i hi he d hd1 hd6
    exact checked_even (⟨i,by omega⟩ : Fin 17) he
      (⟨d,by omega⟩ : Fin 7) hd1
  · intro i hi ho d hd1 hd6
    exact checked_odd (⟨i,by omega⟩ : Fin 16) ho
      (⟨d,by omega⟩ : Fin 7) hd1

theorem saved_observations :
    EvenFourSixEighteenTurn.Values A ∧ L 6 1=1 := by
  constructor
  · unfold EvenFourSixEighteenTurn.Values
    decide +kernel
  · decide +kernel

/-- The exact saved assignment witnesses consistency of the local premises. -/
theorem exists_rules_countermodel :
    ∃ a l h : Nat → Nat → Nat,
      EvenFourSixEighteenTurn.Rules a l h ∧
      EvenFourSixEighteenTurn.Values a ∧ l 6 1=1 := by
  exact ⟨A,L,H,saved_rules,saved_observations.1,saved_observations.2⟩

/-- The coefficient word alone cannot yield an exclusion from these Rules. -/
theorem not_values_exclusion :
    ¬ (∀ a l h : Nat → Nat → Nat,
      EvenFourSixEighteenTurn.Rules a l h →
      EvenFourSixEighteenTurn.Values a → False) := by
  intro excluded
  exact excluded A L H saved_rules saved_observations.1

#print axioms UniformSixRelaxationProbe.EvenFourSixEighteenLowSixOneCountermodel.saved_rules
#print axioms UniformSixRelaxationProbe.EvenFourSixEighteenLowSixOneCountermodel.saved_observations
#print axioms UniformSixRelaxationProbe.EvenFourSixEighteenLowSixOneCountermodel.exists_rules_countermodel
#print axioms UniformSixRelaxationProbe.EvenFourSixEighteenLowSixOneCountermodel.not_values_exclusion

end UniformSixRelaxationProbe.EvenFourSixEighteenLowSixOneCountermodel
