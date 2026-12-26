import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! Exact finite model for the saved Query22 scalar twelve-row word.
All226 assigned cells are transcribed from the original finite-stencil result.
Unassigned cells and all coordinates outside rows0..11/depths0..7 are zero.
This certifies only the stated local Rules and observed values/inlets.
There is no cyclic closing equation, Fields witness or physical realization. -/
namespace UniformSixRelaxationProbe.Query22W12FiniteModel
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def aTable : List (List Nat) :=
[
  [0, 17, 0, 9, 12, 18, 1, 3],
  [0, 8, 10, 2, 12, 10, 4, 0],
  [0, 17, 0, 6, 5, 1, 9, 4],
  [0, 8, 6, 11, 6, 11, 4, 0],
  [0, 17, 13, 2, 14, 2, 9, 3],
  [0, 12, 6, 7, 7, 11, 12, 0],
  [0, 5, 13, 14, 15, 3, 6, 4],
  [0, 9, 9, 11, 9, 9, 10, 0],
  [0, 0, 0, 4, 0, 0, 1, 0],
  [0, 0, 4, 4, 0, 1, 1, 0],
  [0, 0, 8, 8, 0, 2, 2, 0],
  [0, 8, 16, 8, 2, 4, 2, 0]
]

private def lTable : List (List Nat) :=
[
  [0, 0, 1, 1, 1, 0, 0, 0],
  [0, 1, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 1, 0, 1, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 1, 0],
  [0, 1, 1, 1, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0]
]

private def hTable : List (List Nat) :=
[
  [0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 1, 0, 1, 1, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 1, 0, 0],
  [0, 1, 1, 0, 1, 0, 0, 0],
  [1, 1, 0, 0, 0, 1, 1, 0],
  [0, 0, 1, 1, 1, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0]
]

def A (i d : Nat) : Nat :=
  if i < 12 ∧ d < 8 then (aTable.getD i []).getD d 0 else 0

def L (i d : Nat) : Nat :=
  if i < 12 ∧ d < 8 then (lTable.getD i []).getD d 0 else 0

def H (i d : Nat) : Nat :=
  if i < 12 ∧ d < 8 then (hTable.getD i []).getD d 0 else 0

def Values (a : Nat → Nat → Nat) : Prop :=
  a 0 1=17 ∧ a 1 1=8 ∧ a 2 1=17 ∧ a 3 1=8 ∧ a 4 1=17 ∧ a 5 1=12 ∧ a 6 1=5 ∧ a 7 1=9 ∧ a 8 1=0 ∧ a 9 1=0 ∧ a 10 1=0 ∧ a 11 1=8

def Inlets (l : Nat → Nat → Nat) : Prop :=
  l 0 1=0 ∧ l 1 1=1 ∧ l 2 1=0 ∧ l 3 1=0 ∧ l 4 1=1 ∧ l 5 1=0 ∧ l 6 1=1 ∧ l 7 1=1 ∧ l 8 1=0 ∧ l 9 1=0 ∧ l 10 1=0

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

theorem saved_values : Values A := by
  unfold Values
  decide +kernel

theorem saved_inlets : Inlets L := by
  unfold Inlets
  decide +kernel

theorem exists_stencil_model :
    ∃ a l h : Nat → Nat → Nat,
      EvenSeventeenTwelveLowOneTurn.Rules a l h ∧ Values a ∧ Inlets l := by
  exact ⟨A,L,H,saved_rules,saved_values,saved_inlets⟩

theorem not_local_exclusion :
    ¬ (∀ a l h : Nat → Nat → Nat,
      EvenSeventeenTwelveLowOneTurn.Rules a l h → Values a → Inlets l → False) := by
  intro excluded
  exact excluded A L H saved_rules saved_values saved_inlets

#print axioms UniformSixRelaxationProbe.Query22W12FiniteModel.saved_rules
#print axioms UniformSixRelaxationProbe.Query22W12FiniteModel.saved_values
#print axioms UniformSixRelaxationProbe.Query22W12FiniteModel.saved_inlets
#print axioms UniformSixRelaxationProbe.Query22W12FiniteModel.exists_stencil_model
#print axioms UniformSixRelaxationProbe.Query22W12FiniteModel.not_local_exclusion
end UniformSixRelaxationProbe.Query22W12FiniteModel
