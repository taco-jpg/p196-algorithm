import P196.UniformSixRelaxationProbe.Query22PeriodicTwelveRules

/-! Literal certificate from the sole saved period12 query.
All312 assigned cells are copied exactly; the48 unused table cells are zero.
The finite cyclic rules include every row11-to-row0 law. Repeating the
certificate gives all-time local laws at this fixed finite depth only.
No physical Fields history, spatial completion or original196 entry is claimed. -/
namespace UniformSixRelaxationProbe.Query22PeriodicTwelveModel
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def aTable : List (List Nat) :=
[
  [0, 5, 9, 17, 0, 9, 12, 18, 10, 3],
  [0, 15, 7, 8, 10, 2, 12, 10, 4, 0],
  [0, 11, 15, 17, 0, 6, 5, 1, 9, 4],
  [0, 8, 14, 8, 6, 11, 6, 11, 4, 0],
  [0, 17, 8, 17, 13, 2, 14, 2, 9, 2],
  [0, 16, 16, 12, 6, 7, 7, 12, 2, 0],
  [0, 14, 14, 5, 13, 14, 15, 4, 5, 2],
  [0, 10, 10, 9, 9, 11, 10, 9, 7, 0],
  [0, 2, 2, 0, 0, 4, 1, 9, 16, 0],
  [0, 4, 2, 0, 4, 5, 11, 6, 7, 0],
  [0, 8, 4, 0, 8, 11, 2, 13, 14, 0],
  [0, 12, 4, 8, 10, 4, 6, 9, 5, 0]
]

private def lTable : List (List Nat) :=
[
  [0, 1, 1, 0, 1, 1, 1, 1, 0, 0],
  [0, 0, 0, 1, 0, 1, 1, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 1, 1, 0],
  [0, 1, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 1, 1, 0, 1, 0, 1, 1, 0],
  [0, 1, 1, 0, 0, 0, 1, 0, 0, 0],
  [0, 1, 0, 1, 1, 1, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
]

private def hTable : List (List Nat) :=
[
  [0, 0, 0, 1, 0, 0, 1, 1, 1, 0],
  [1, 1, 0, 0, 1, 0, 1, 1, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 1, 0, 0, 0],
  [1, 1, 1, 1, 0, 0, 0, 1, 0, 0],
  [0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 1, 0],
  [1, 1, 0, 0, 1, 0, 0, 0, 0, 0]
]

def A (i d : Nat) : Nat :=
  if i < 12 ∧ d < 10 then (aTable.getD i []).getD d 0 else 0

def L (i d : Nat) : Nat :=
  if i < 12 ∧ d < 10 then (lTable.getD i []).getD d 0 else 0

def H (i d : Nat) : Nat :=
  if i < 12 ∧ d < 10 then (hTable.getD i []).getD d 0 else 0

private theorem checked_coefficient_bounds :
    ∀ i : Fin 12, ∀ d : Fin 10, 1≤d.val → A i.val d.val≤18 := by
  decide +kernel

private theorem checked_inlet_bounds :
    ∀ i : Fin 12, ∀ d : Fin 9, 1≤d.val → L i.val d.val≤1 := by
  decide +kernel

private theorem checked_high_bounds :
    ∀ i : Fin 12, ∀ d : Fin 9, H i.val d.val≤1 := by
  decide +kernel

private theorem checked_low :
    ∀ i : Fin 12, ∀ d : Fin 8, 1≤d.val →
      L i.val d.val=(A i.val (d.val+1)+L i.val (d.val+1))/10 := by
  decide +kernel

private theorem checked_high :
    ∀ i : Fin 12, ∀ d : Fin 9, 1≤d.val →
      H i.val d.val=(A i.val d.val+H i.val (d.val-1))/10 := by
  decide +kernel

private theorem checked_even :
    ∀ i : Fin 12, i.val%2=0 → ∀ d : Fin 9, 1≤d.val →
      A ((i.val+1)%12) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val (d.val+1)+H i.val d.val)%10 := by
  decide +kernel

private theorem checked_odd :
    ∀ i : Fin 12, i.val%2=1 → ∀ d : Fin 9, 1≤d.val →
      A ((i.val+1)%12) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val d.val+H i.val (d.val-1))%10 := by
  decide +kernel

theorem saved_rules : Query22PeriodicTwelveRules.Rules A L H := by
  constructor
  · intro i hi d hd hd9
    exact checked_coefficient_bounds (⟨i,by omega⟩ : Fin 12)
      (⟨d,by omega⟩ : Fin 10) hd
  · intro i hi d hd hd8
    exact checked_inlet_bounds (⟨i,by omega⟩ : Fin 12)
      (⟨d,by omega⟩ : Fin 9) hd
  · intro i hi d hd8
    exact checked_high_bounds (⟨i,by omega⟩ : Fin 12)
      (⟨d,by omega⟩ : Fin 9)
  · intro i hi d hd hd7
    exact checked_low (⟨i,by omega⟩ : Fin 12)
      (⟨d,by omega⟩ : Fin 8) hd
  · intro i hi d hd hd8
    exact checked_high (⟨i,by omega⟩ : Fin 12)
      (⟨d,by omega⟩ : Fin 9) hd
  · intro i hi he d hd hd8
    exact checked_even (⟨i,by omega⟩ : Fin 12) he
      (⟨d,by omega⟩ : Fin 9) hd
  · intro i hi ho d hd hd8
    exact checked_odd (⟨i,by omega⟩ : Fin 12) ho
      (⟨d,by omega⟩ : Fin 9) hd

theorem saved_values : Query22PeriodicTwelveRules.Values A := by
  unfold Query22PeriodicTwelveRules.Values
  decide +kernel

theorem saved_inlets : Query22PeriodicTwelveRules.Inlets L := by
  unfold Query22PeriodicTwelveRules.Inlets
  decide +kernel

theorem exists_periodic_strip :
    ∃ a l h : Nat → Nat → Nat,
      Query22PeriodicTwelveRules.Rules a l h ∧
      Query22PeriodicTwelveRules.Values a ∧ Query22PeriodicTwelveRules.Inlets l := by
  exact ⟨A,L,H,saved_rules,saved_values,saved_inlets⟩

theorem infinite_time_fixed_depth :
    ∃ a l h : Nat → Nat → Nat,
      Query22PeriodicTwelveRules.InfiniteRules a l h ∧
      Query22PeriodicTwelveRules.InfiniteValues a ∧ Query22PeriodicTwelveRules.InfiniteInlets l ∧
      Query22PeriodicTwelveRules.Periodic12 a ∧ Query22PeriodicTwelveRules.Periodic12 l ∧
      Query22PeriodicTwelveRules.Periodic12 h := by
  exact Query22PeriodicTwelveRules.infinite_model_of_finite A L H
    saved_rules saved_values saved_inlets

theorem not_infinite_time_exclusion :
    ¬ (∀ a l h : Nat → Nat → Nat,
      Query22PeriodicTwelveRules.InfiniteRules a l h →
      Query22PeriodicTwelveRules.InfiniteValues a → Query22PeriodicTwelveRules.InfiniteInlets l → False) := by
  intro excluded
  obtain ⟨a,l,h,hr,hv,hl,_ha,_hl,_hh⟩ := infinite_time_fixed_depth
  exact excluded a l h hr hv hl

#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveModel.saved_rules
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveModel.saved_values
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveModel.saved_inlets
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveModel.exists_periodic_strip
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveModel.infinite_time_fixed_depth
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveModel.not_infinite_time_exclusion
end UniformSixRelaxationProbe.Query22PeriodicTwelveModel
