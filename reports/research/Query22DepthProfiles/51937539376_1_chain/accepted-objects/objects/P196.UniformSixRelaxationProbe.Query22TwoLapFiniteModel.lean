import P196.UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules

/-! Exact finite shared-array model for the sole Query22 two-observed-lap test.
All606 assigned cells are copied from its saved SAT witness. The114 remaining
cells and all coordinates outside rows0..23/depths0..9 are zero. The overlapping
time windows share the SAME arrays. No periodic hidden history, Fields witness,
physical realization or orbit is supplied. -/
namespace UniformSixRelaxationProbe.Query22TwoLapFiniteModel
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
  [0, 17, 8, 17, 13, 2, 14, 2, 9, 2],
  [0, 16, 16, 12, 6, 7, 7, 12, 2, 0],
  [0, 14, 14, 5, 13, 14, 15, 4, 5, 0],
  [0, 10, 10, 9, 9, 11, 10, 9, 5, 0],
  [0, 2, 2, 0, 0, 4, 1, 9, 11, 8],
  [0, 4, 2, 0, 4, 5, 11, 1, 11, 0],
  [0, 8, 4, 0, 8, 11, 2, 4, 3, 9],
  [0, 12, 4, 8, 10, 4, 6, 7, 12, 0],
  [0, 5, 9, 17, 0, 9, 12, 15, 5, 5],
  [0, 15, 7, 8, 10, 2, 9, 11, 10, 0],
  [0, 11, 15, 17, 0, 6, 9, 3, 2, 7],
  [0, 8, 14, 8, 6, 15, 12, 5, 9, 0],
  [0, 17, 8, 17, 13, 11, 5, 11, 18, 3],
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
  [0, 0, 1, 1, 0, 1, 0, 1, 1, 0],
  [0, 1, 1, 0, 0, 0, 1, 0, 0, 0],
  [0, 1, 0, 1, 1, 1, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 1, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 1, 0],
  [0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 1, 1, 1, 0],
  [0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 1, 1, 1, 0, 1, 1, 0, 0],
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
  [1, 1, 1, 1, 0, 0, 0, 1, 0, 0],
  [0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, 0, 1, 0],
  [0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, 1, 1, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 1, 0, 0, 0],
  [0, 1, 0, 1, 1, 1, 0, 1, 1, 0],
  [1, 1, 1, 1, 0, 0, 0, 1, 1, 0],
  [0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def A (i d : Nat) : Nat :=
  if i < 24 ∧ d < 10 then (aTable.getD i []).getD d 0 else 0

def L (i d : Nat) : Nat :=
  if i < 24 ∧ d < 10 then (lTable.getD i []).getD d 0 else 0

def H (i d : Nat) : Nat :=
  if i < 24 ∧ d < 10 then (hTable.getD i []).getD d 0 else 0

def Values (a : Nat → Nat → Nat) : Prop :=
  a 0 1=5 ∧ a 0 2=9 ∧ a 0 3=17 ∧ a 1 1=15 ∧ a 1 2=7 ∧ a 1 3=8 ∧ a 2 1=11 ∧ a 2 2=15 ∧ a 2 3=17 ∧ a 3 1=8 ∧ a 3 2=14 ∧ a 3 3=8 ∧ a 4 1=17 ∧ a 4 2=8 ∧ a 4 3=17 ∧ a 5 1=16 ∧ a 5 2=16 ∧ a 5 3=12 ∧ a 6 1=14 ∧ a 6 2=14 ∧ a 6 3=5 ∧ a 7 1=10 ∧ a 7 2=10 ∧ a 7 3=9 ∧ a 8 1=2 ∧ a 8 2=2 ∧ a 8 3=0 ∧ a 9 1=4 ∧ a 9 2=2 ∧ a 9 3=0 ∧ a 10 1=8 ∧ a 10 2=4 ∧ a 10 3=0 ∧ a 11 1=12 ∧ a 11 2=4 ∧ a 11 3=8 ∧ a 12 1=5 ∧ a 12 2=9 ∧ a 12 3=17 ∧ a 13 1=15 ∧ a 13 2=7 ∧ a 13 3=8 ∧ a 14 1=11 ∧ a 14 2=15 ∧ a 14 3=17 ∧ a 15 1=8 ∧ a 15 2=14 ∧ a 15 3=8 ∧ a 16 1=17 ∧ a 16 2=8 ∧ a 16 3=17 ∧ a 17 1=16 ∧ a 17 2=16 ∧ a 17 3=12 ∧ a 18 1=14 ∧ a 18 2=14 ∧ a 18 3=5 ∧ a 19 1=10 ∧ a 19 2=10 ∧ a 19 3=9 ∧ a 20 1=2 ∧ a 20 2=2 ∧ a 20 3=0 ∧ a 21 1=4 ∧ a 21 2=2 ∧ a 21 3=0 ∧ a 22 1=8 ∧ a 22 2=4 ∧ a 22 3=0 ∧ a 23 1=12 ∧ a 23 2=4 ∧ a 23 3=8

def Inlets (l : Nat → Nat → Nat) : Prop :=
  l 0 1=1 ∧ l 0 2=1 ∧ l 0 3=0 ∧ l 1 1=0 ∧ l 1 2=0 ∧ l 1 3=1 ∧ l 2 1=1 ∧ l 2 2=1 ∧ l 2 3=0 ∧ l 3 1=1 ∧ l 3 2=0 ∧ l 3 3=0 ∧ l 4 1=0 ∧ l 4 2=1 ∧ l 4 3=1 ∧ l 5 1=1 ∧ l 5 2=1 ∧ l 5 3=0 ∧ l 6 1=1 ∧ l 6 2=0 ∧ l 6 3=1 ∧ l 7 1=1 ∧ l 7 2=1 ∧ l 7 3=1 ∧ l 8 1=0 ∧ l 8 2=0 ∧ l 8 3=0 ∧ l 9 1=0 ∧ l 9 2=0 ∧ l 9 3=0 ∧ l 10 1=0 ∧ l 10 2=0 ∧ l 10 3=0 ∧ l 11 1=0 ∧ l 11 2=0 ∧ l 11 3=1 ∧ l 12 1=1 ∧ l 12 2=1 ∧ l 12 3=0 ∧ l 13 1=0 ∧ l 13 2=0 ∧ l 13 3=1 ∧ l 14 1=1 ∧ l 14 2=1 ∧ l 14 3=0 ∧ l 15 1=1 ∧ l 15 2=0 ∧ l 15 3=0 ∧ l 16 1=0 ∧ l 16 2=1 ∧ l 16 3=1 ∧ l 17 1=1 ∧ l 17 2=1 ∧ l 17 3=0 ∧ l 18 1=1 ∧ l 18 2=0 ∧ l 18 3=1 ∧ l 19 1=1 ∧ l 19 2=1 ∧ l 19 3=1 ∧ l 20 1=0 ∧ l 20 2=0 ∧ l 20 3=0 ∧ l 21 1=0 ∧ l 21 2=0 ∧ l 21 3=0 ∧ l 22 1=0 ∧ l 22 2=0 ∧ l 22 3=0

private theorem checked_bounds :
    ∀ i : Fin 23, ∀ d : Fin 10,
      A i.val d.val≤18 ∧ L i.val d.val≤1 ∧ H i.val d.val≤1 := by
  decide +kernel

private theorem checked_low :
    ∀ i : Fin 23, ∀ d : Fin 8, 1≤d.val →
      L i.val d.val=(A i.val (d.val+1)+L i.val (d.val+1))/10 := by
  decide +kernel

private theorem checked_high :
    ∀ i : Fin 23, ∀ d : Fin 9, 1≤d.val →
      H i.val d.val=(A i.val d.val+H i.val (d.val-1))/10 := by
  decide +kernel

private theorem checked_even :
    ∀ i : Fin 23, i.val%2=0 → ∀ d : Fin 9, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val (d.val+1)+H i.val d.val)%10 := by
  decide +kernel

private theorem checked_odd :
    ∀ i : Fin 22, i.val%2=1 → ∀ d : Fin 9, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val d.val+H i.val (d.val-1))%10 := by
  decide +kernel

private theorem all_bounds (i : Nat) (hi : i≤22) (d : Nat) :
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1 := by
  by_cases hd : d<10
  · exact checked_bounds (⟨i,by omega⟩ : Fin 23) (⟨d,hd⟩ : Fin 10)
  · simp [A,L,H,hd]

private theorem base_rules (k : Nat) (hk : k≤12) (he : k%2=0) :
    EvenSeventeenTwelveLowOneTurn.Rules
      (fun i d => A (i+k) d) (fun i d => L (i+k) d)
      (fun i d => H (i+k) d) := by
  refine { bounds := ?_, low := ?_, high := ?_, even := ?_, odd := ?_ }
  · intro i hi d
    exact all_bounds (i+k) (by omega) d
  · intro i hi d hd1 hd5
    exact checked_low (⟨i+k,by omega⟩ : Fin 23)
      (⟨d,by omega⟩ : Fin 8) hd1
  · intro i hi d hd1 hd6
    exact checked_high (⟨i+k,by omega⟩ : Fin 23)
      (⟨d,by omega⟩ : Fin 9) hd1
  · intro i hi heven d hd1 hd6
    have hp : (i+k)%2=0 := by omega
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      checked_even (⟨i+k,by omega⟩ : Fin 23) hp
        (⟨d,by omega⟩ : Fin 9) hd1
  · intro i hi hodd d hd1 hd6
    have hp : (i+k)%2=1 := by omega
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      checked_odd (⟨i+k,by omega⟩ : Fin 22) hp
        (⟨d,by omega⟩ : Fin 9) hd1

private theorem shifted_rules (k : Nat) (hk : k≤12) (he : k%2=0) :
    EvenSeventeenTwelveLowOneTurn.Rules
      (fun i d => A (i+k) (d+2)) (fun i d => L (i+k) (d+2))
      (fun i d => H (i+k) (d+2)) := by
  refine { bounds := ?_, low := ?_, high := ?_, even := ?_, odd := ?_ }
  · intro i hi d
    exact all_bounds (i+k) (by omega) (d+2)
  · intro i hi d hd1 hd5
    have heq : d+2+1=d+1+2 := by omega
    simpa only [heq] using
      checked_low (⟨i+k,by omega⟩ : Fin 23)
        (⟨d+2,by omega⟩ : Fin 8) (by change 1 ≤ d+2; omega)
  · intro i hi d hd1 hd6
    have hp : d+2-1=d-1+2 := by omega
    simpa only [hp] using
      checked_high (⟨i+k,by omega⟩ : Fin 23)
        (⟨d+2,by omega⟩ : Fin 9) (by change 1 ≤ d+2; omega)
  · intro i hi heven d hd1 hd6
    have heq : d+2+1=d+1+2 := by omega
    have hp : (i+k)%2=0 := by omega
    have htime : i+k+1=i+1+k := by omega
    simpa only [heq,htime] using
      checked_even (⟨i+k,by omega⟩ : Fin 23) hp
        (⟨d+2,by omega⟩ : Fin 9) (by change 1 ≤ d+2; omega)
  · intro i hi hodd d hd1 hd6
    have hd : d+2-1=d-1+2 := by omega
    have hp : (i+k)%2=1 := by omega
    simpa only [hd,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      checked_odd (⟨i+k,by omega⟩ : Fin 22) hp
        (⟨d+2,by omega⟩ : Fin 9) (by change 1 ≤ d+2; omega)

private theorem coupled_rules (k : Nat) (hk : k≤12) (he : k%2=0) :
    Query22CoupledTwelveRules.Rules
      (fun i d => A (i+k) d) (fun i d => L (i+k) d)
      (fun i d => H (i+k) d) :=
  ⟨base_rules k hk he,shifted_rules k hk he⟩

theorem saved_rules : Query22TwoLapTwentyFourRules.Rules A L H := by
  refine ⟨?_,coupled_rules 10 (by decide) (by decide),
    coupled_rules 12 (by decide) (by decide)⟩
  simpa only [Nat.add_zero] using coupled_rules 0 (by decide) (by decide)

theorem saved_values : Values A := by
  unfold Values
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem saved_inlets : Inlets L := by
  unfold Inlets
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem exists_stencil_model :
    ∃ a l h : Nat → Nat → Nat,
      Query22TwoLapTwentyFourRules.Rules a l h ∧ Values a ∧ Inlets l := by
  exact ⟨A,L,H,saved_rules,saved_values,saved_inlets⟩

theorem not_local_exclusion :
    ¬ (∀ a l h : Nat → Nat → Nat,
      Query22TwoLapTwentyFourRules.Rules a l h → Values a → Inlets l → False) := by
  intro excluded
  exact excluded A L H saved_rules saved_values saved_inlets

#print axioms UniformSixRelaxationProbe.Query22TwoLapFiniteModel.saved_rules
#print axioms UniformSixRelaxationProbe.Query22TwoLapFiniteModel.saved_values
#print axioms UniformSixRelaxationProbe.Query22TwoLapFiniteModel.saved_inlets
#print axioms UniformSixRelaxationProbe.Query22TwoLapFiniteModel.exists_stencil_model
#print axioms UniformSixRelaxationProbe.Query22TwoLapFiniteModel.not_local_exclusion
end UniformSixRelaxationProbe.Query22TwoLapFiniteModel
