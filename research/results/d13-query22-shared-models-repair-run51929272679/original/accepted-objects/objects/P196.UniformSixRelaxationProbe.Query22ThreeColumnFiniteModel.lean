import P196.UniformSixRelaxationProbe.Query22CoupledTwelveRules

/-! Exact finite shared-array model for the original Query22 three-column test.
All294 assigned cells are copied from its sole saved SAT result.
The66 remaining cells and all coordinates outside rows0..11/depths0..9 are zero.
Both depth-offset Rules use the SAME arrays. This witnesses only the finite
local statement; no Fields history, cyclic hidden carries or orbit is supplied. -/
namespace UniformSixRelaxationProbe.Query22ThreeColumnFiniteModel
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def aTable : List (List Nat) :=
[
  [0, 5, 9, 17, 0, 9, 12, 18, 1, 3],
  [0, 15, 7, 8, 10, 2, 12, 10, 4, 0],
  [0, 11, 15, 17, 0, 6, 5, 1, 9, 4],
  [0, 8, 14, 8, 6, 11, 6, 11, 4, 0],
  [0, 17, 8, 17, 13, 2, 14, 2, 9, 3],
  [0, 16, 16, 12, 6, 7, 7, 11, 12, 0],
  [0, 14, 14, 5, 13, 14, 15, 3, 6, 4],
  [0, 10, 10, 9, 9, 11, 9, 9, 10, 0],
  [0, 2, 2, 0, 0, 4, 0, 0, 1, 0],
  [0, 4, 2, 0, 4, 4, 0, 1, 1, 0],
  [0, 8, 4, 0, 8, 8, 0, 2, 2, 0],
  [0, 12, 4, 8, 16, 8, 2, 4, 2, 0]
]

private def lTable : List (List Nat) :=
[
  [0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 1, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 1, 1, 0],
  [0, 1, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 1, 1, 0, 1, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 1, 1, 1, 0],
  [0, 1, 0, 1, 1, 1, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def hTable : List (List Nat) :=
[
  [0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [1, 1, 0, 0, 1, 0, 1, 1, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 1, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 1, 1, 0],
  [0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def A (i d : Nat) : Nat :=
  if i < 12 ∧ d < 10 then (aTable.getD i []).getD d 0 else 0

def L (i d : Nat) : Nat :=
  if i < 12 ∧ d < 10 then (lTable.getD i []).getD d 0 else 0

def H (i d : Nat) : Nat :=
  if i < 12 ∧ d < 10 then (hTable.getD i []).getD d 0 else 0

def Values (a : Nat → Nat → Nat) : Prop :=
  a 0 1=5 ∧ a 0 2=9 ∧ a 0 3=17 ∧ a 1 1=15 ∧ a 1 2=7 ∧ a 1 3=8 ∧ a 2 1=11 ∧ a 2 2=15 ∧ a 2 3=17 ∧ a 3 1=8 ∧ a 3 2=14 ∧ a 3 3=8 ∧ a 4 1=17 ∧ a 4 2=8 ∧ a 4 3=17 ∧ a 5 1=16 ∧ a 5 2=16 ∧ a 5 3=12 ∧ a 6 1=14 ∧ a 6 2=14 ∧ a 6 3=5 ∧ a 7 1=10 ∧ a 7 2=10 ∧ a 7 3=9 ∧ a 8 1=2 ∧ a 8 2=2 ∧ a 8 3=0 ∧ a 9 1=4 ∧ a 9 2=2 ∧ a 9 3=0 ∧ a 10 1=8 ∧ a 10 2=4 ∧ a 10 3=0 ∧ a 11 1=12 ∧ a 11 2=4 ∧ a 11 3=8

def Inlets (l : Nat → Nat → Nat) : Prop :=
  l 0 1=1 ∧ l 0 2=1 ∧ l 0 3=0 ∧ l 1 1=0 ∧ l 1 2=0 ∧ l 1 3=1 ∧ l 2 1=1 ∧ l 2 2=1 ∧ l 2 3=0 ∧ l 3 1=1 ∧ l 3 2=0 ∧ l 3 3=0 ∧ l 4 1=0 ∧ l 4 2=1 ∧ l 4 3=1 ∧ l 5 1=1 ∧ l 5 2=1 ∧ l 5 3=0 ∧ l 6 1=1 ∧ l 6 2=0 ∧ l 6 3=1 ∧ l 7 1=1 ∧ l 7 2=1 ∧ l 7 3=1 ∧ l 8 1=0 ∧ l 8 2=0 ∧ l 8 3=0 ∧ l 9 1=0 ∧ l 9 2=0 ∧ l 9 3=0 ∧ l 10 1=0 ∧ l 10 2=0 ∧ l 10 3=0

private theorem checked_bounds :
    ∀ i : Fin 11, ∀ d : Fin 10,
      A i.val d.val≤18 ∧ L i.val d.val≤1 ∧ H i.val d.val≤1 := by
  decide +kernel

private theorem checked_low :
    ∀ i : Fin 11, ∀ d : Fin 8, 1≤d.val →
      L i.val d.val=(A i.val (d.val+1)+L i.val (d.val+1))/10 := by
  decide +kernel

private theorem checked_high :
    ∀ i : Fin 11, ∀ d : Fin 9, 1≤d.val →
      H i.val d.val=(A i.val d.val+H i.val (d.val-1))/10 := by
  decide +kernel

private theorem checked_even :
    ∀ i : Fin 11, i.val%2=0 → ∀ d : Fin 9, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val (d.val+1)+H i.val d.val)%10 := by
  decide +kernel

private theorem checked_odd :
    ∀ i : Fin 10, i.val%2=1 → ∀ d : Fin 9, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val d.val+H i.val (d.val-1))%10 := by
  decide +kernel

private theorem all_bounds (i : Nat) (hi : i≤10) (d : Nat) :
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1 := by
  by_cases hd : d<10
  · exact checked_bounds (⟨i,by omega⟩ : Fin 11) (⟨d,hd⟩ : Fin 10)
  · simp [A,L,H,hd]

private theorem base_rules : EvenSeventeenTwelveLowOneTurn.Rules A L H := by
  refine { bounds := all_bounds, low := ?_, high := ?_, even := ?_, odd := ?_ }
  · intro i hi d hd1 hd5
    exact checked_low (⟨i,by omega⟩ : Fin 11) (⟨d,by omega⟩ : Fin 8) hd1
  · intro i hi d hd1 hd6
    exact checked_high (⟨i,by omega⟩ : Fin 11) (⟨d,by omega⟩ : Fin 9) hd1
  · intro i hi he d hd1 hd6
    exact checked_even (⟨i,by omega⟩ : Fin 11) he
      (⟨d,by omega⟩ : Fin 9) hd1
  · intro i hi ho d hd1 hd6
    exact checked_odd (⟨i,by omega⟩ : Fin 10) ho
      (⟨d,by omega⟩ : Fin 9) hd1

private theorem shifted_rules :
    EvenSeventeenTwelveLowOneTurn.Rules
      (fun i d => A i (d+2)) (fun i d => L i (d+2))
      (fun i d => H i (d+2)) := by
  refine { bounds := ?_, low := ?_, high := ?_, even := ?_, odd := ?_ }
  · intro i hi d
    exact all_bounds i hi (d+2)
  · intro i hi d hd1 hd5
    have he : d+2+1=d+1+2 := by omega
    simpa only [he] using
      checked_low (⟨i,by omega⟩ : Fin 11) (⟨d+2,by omega⟩ : Fin 8) (by change 1 ≤ d+2; omega)
  · intro i hi d hd1 hd6
    have hp : d+2-1=d-1+2 := by omega
    simpa only [hp] using
      checked_high (⟨i,by omega⟩ : Fin 11) (⟨d+2,by omega⟩ : Fin 9) (by change 1 ≤ d+2; omega)
  · intro i hi heven d hd1 hd6
    have he : d+2+1=d+1+2 := by omega
    simpa only [he] using
      checked_even (⟨i,by omega⟩ : Fin 11) heven
        (⟨d+2,by omega⟩ : Fin 9) (by change 1 ≤ d+2; omega)
  · intro i hi hodd d hd1 hd6
    have hp : d+2-1=d-1+2 := by omega
    simpa only [hp] using
      checked_odd (⟨i,by omega⟩ : Fin 10) hodd
        (⟨d+2,by omega⟩ : Fin 9) (by change 1 ≤ d+2; omega)

theorem saved_rules : Query22CoupledTwelveRules.Rules A L H :=
  ⟨base_rules,shifted_rules⟩

theorem saved_values : Values A := by
  unfold Values
  decide +kernel

theorem saved_inlets : Inlets L := by
  unfold Inlets
  decide +kernel

theorem exists_stencil_model :
    ∃ a l h : Nat → Nat → Nat, Query22CoupledTwelveRules.Rules a l h ∧ Values a ∧ Inlets l := by
  exact ⟨A,L,H,saved_rules,saved_values,saved_inlets⟩

theorem not_local_exclusion :
    ¬ (∀ a l h : Nat → Nat → Nat,
      Query22CoupledTwelveRules.Rules a l h → Values a → Inlets l → False) := by
  intro excluded
  exact excluded A L H saved_rules saved_values saved_inlets

#print axioms UniformSixRelaxationProbe.Query22ThreeColumnFiniteModel.saved_rules
#print axioms UniformSixRelaxationProbe.Query22ThreeColumnFiniteModel.saved_values
#print axioms UniformSixRelaxationProbe.Query22ThreeColumnFiniteModel.saved_inlets
#print axioms UniformSixRelaxationProbe.Query22ThreeColumnFiniteModel.exists_stencil_model
#print axioms UniformSixRelaxationProbe.Query22ThreeColumnFiniteModel.not_local_exclusion
end UniformSixRelaxationProbe.Query22ThreeColumnFiniteModel
