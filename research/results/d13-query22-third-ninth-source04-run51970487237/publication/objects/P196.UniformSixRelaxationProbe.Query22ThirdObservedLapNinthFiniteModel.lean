import P196.UniformSixRelaxationProbe.Query22ThirdObservedLapNinthRules
import P196.UniformSixRelaxationProbe.Query22TwoLapFiniteModel

/-! Exact finite model of the saved third-observed-lap continuation.
All 1024 assigned cells are copied from original result 9bb164ec.
The 164 other cells of the 36-by-11 tables and every outside coordinate are zero.
The same arrays satisfy all 910 finite laws and both overlapping observations.
No equality between hidden laps is assumed. Physical realization is not a conclusion. -/
namespace UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def aTable : List (List Nat) :=
[
  [0, 5, 9, 17, 0, 9, 12, 18, 1, 3, 1],
  [0, 15, 7, 8, 10, 2, 12, 10, 4, 4, 0],
  [0, 11, 15, 17, 0, 6, 5, 1, 9, 9, 5],
  [0, 8, 14, 8, 6, 11, 6, 11, 9, 5, 0],
  [0, 17, 8, 17, 13, 2, 14, 2, 9, 12, 2],
  [0, 16, 16, 12, 6, 7, 7, 12, 2, 5, 0],
  [0, 14, 14, 5, 13, 14, 15, 4, 5, 11, 8],
  [0, 10, 10, 9, 9, 11, 10, 9, 7, 10, 0],
  [0, 2, 2, 0, 0, 4, 1, 9, 16, 0, 0],
  [0, 4, 2, 0, 4, 5, 11, 6, 7, 0, 0],
  [0, 8, 4, 0, 8, 11, 2, 13, 14, 0, 1],
  [0, 12, 4, 8, 10, 4, 6, 9, 5, 1, 0],
  [0, 5, 9, 17, 0, 9, 12, 18, 10, 3, 1],
  [0, 15, 7, 8, 10, 2, 12, 10, 4, 4, 0],
  [0, 11, 15, 17, 0, 6, 5, 1, 9, 9, 7],
  [0, 8, 14, 8, 6, 11, 6, 11, 9, 7, 0],
  [0, 17, 8, 17, 13, 2, 14, 2, 9, 16, 3],
  [0, 16, 16, 12, 6, 7, 7, 12, 6, 10, 0],
  [0, 14, 14, 5, 13, 14, 15, 4, 14, 0, 9],
  [0, 10, 10, 9, 9, 11, 10, 9, 5, 9, 0],
  [0, 2, 2, 0, 0, 4, 1, 9, 11, 18, 5],
  [0, 4, 2, 0, 4, 5, 11, 1, 11, 14, 0],
  [0, 8, 4, 0, 8, 11, 2, 4, 3, 9, 3],
  [0, 12, 4, 8, 10, 4, 6, 7, 12, 12, 0],
  [0, 5, 9, 17, 0, 9, 12, 15, 5, 5, 8],
  [0, 15, 7, 8, 10, 2, 9, 11, 10, 13, 0],
  [0, 11, 15, 17, 0, 6, 9, 3, 2, 7, 1],
  [0, 8, 14, 8, 6, 15, 12, 5, 9, 8, 0],
  [0, 17, 8, 17, 13, 11, 5, 11, 18, 17, 9],
  [0, 16, 16, 12, 6, 7, 7, 11, 17, 7, 0],
  [0, 14, 14, 5, 13, 14, 15, 3, 15, 15, 9],
  [0, 10, 10, 9, 9, 11, 9, 9, 12, 5, 0],
  [0, 2, 2, 0, 0, 4, 0, 0, 5, 11, 9],
  [0, 4, 2, 0, 4, 4, 0, 5, 7, 1, 0],
  [0, 8, 4, 0, 8, 8, 0, 10, 14, 2, 0],
  [0, 12, 4, 8, 16, 8, 1, 6, 7, 2, 0]
]

private def lTable : List (List Nat) :=
[
  [0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0],
  [0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0],
  [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0],
  [0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0],
  [0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0],
  [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0],
  [0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
  [0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0],
  [0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0],
  [0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0],
  [0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0],
  [0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0],
  [0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0],
  [0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0],
  [0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0],
  [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0],
  [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def hTable : List (List Nat) :=
[
  [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0],
  [1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0],
  [1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0],
  [0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0],
  [1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0],
  [1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0],
  [0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0],
  [1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0],
  [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0],
  [0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0],
  [1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0],
  [0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def A (i d : Nat) : Nat :=
  if i < 36 ∧ d < 11 then (aTable.getD i []).getD d 0 else 0

def L (i d : Nat) : Nat :=
  if i < 36 ∧ d < 11 then (lTable.getD i []).getD d 0 else 0

def H (i d : Nat) : Nat :=
  if i < 36 ∧ d < 11 then (hTable.getD i []).getD d 0 else 0

private theorem checked_bounds :
    ∀ i : Fin 35, ∀ d : Fin 11,
      A i.val d.val≤18 ∧ L i.val d.val≤1 ∧ H i.val d.val≤1 := by
  decide +kernel

private theorem checked_low :
    ∀ i : Fin 35, ∀ d : Fin 9, 1≤d.val →
      L i.val d.val=(A i.val (d.val+1)+L i.val (d.val+1))/10 := by
  decide +kernel

private theorem checked_high :
    ∀ i : Fin 35, ∀ d : Fin 10, 1≤d.val →
      H i.val d.val=(A i.val d.val+H i.val (d.val-1))/10 := by
  decide +kernel

private theorem checked_even :
    ∀ i : Fin 35, i.val%2=0 → ∀ d : Fin 10, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val (d.val+1)+H i.val d.val)%10 := by
  decide +kernel

private theorem checked_odd :
    ∀ i : Fin 34, i.val%2=1 → ∀ d : Fin 10, 1≤d.val →
      A (i.val+1) d.val=
        (A i.val d.val+L i.val d.val)%10+
        (A i.val d.val+H i.val (d.val-1))%10 := by
  decide +kernel

private theorem all_bounds (i : Nat) (hi : i≤34) (d : Nat) :
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1 := by
  by_cases hd : d<11
  · exact checked_bounds (⟨i,by omega⟩ : Fin 35) (⟨d,hd⟩ : Fin 11)
  · simp [A,L,H,hd]

private theorem local_rules (k : Nat) (hk : k≤24) (he : k%2=0)
    (s : Nat) (hs : s≤3) :
    EvenSeventeenTwelveLowOneTurn.Rules
      (fun i d => A (i+k) (d+s)) (fun i d => L (i+k) (d+s))
      (fun i d => H (i+k) (d+s)) := by
  refine { bounds := ?_, low := ?_, high := ?_, even := ?_, odd := ?_ }
  · intro i hi d
    exact all_bounds (i+k) (by omega) (d+s)
  · intro i hi d hd1 hd5
    have heq : d+s+1=d+1+s := by omega
    simpa only [heq] using
      checked_low (⟨i+k,by omega⟩ : Fin 35)
        (⟨d+s,by omega⟩ : Fin 9) (by change 1≤d+s; omega)
  · intro i hi d hd1 hd6
    have heq : d+s-1=d-1+s := by omega
    simpa only [heq] using
      checked_high (⟨i+k,by omega⟩ : Fin 35)
        (⟨d+s,by omega⟩ : Fin 10) (by change 1≤d+s; omega)
  · intro i hi heven d hd1 hd6
    have heq : d+s+1=d+1+s := by omega
    have hp : (i+k)%2=0 := by omega
    have htime : i+k+1=i+1+k := by omega
    simpa only [heq,htime] using
      checked_even (⟨i+k,by omega⟩ : Fin 35) hp
        (⟨d+s,by omega⟩ : Fin 10) (by change 1≤d+s; omega)
  · intro i hi hodd d hd1 hd6
    have heq : d+s-1=d-1+s := by omega
    have hp : (i+k)%2=1 := by omega
    have htime : i+k+1=i+1+k := by omega
    simpa only [heq,htime] using
      checked_odd (⟨i+k,by omega⟩ : Fin 34) hp
        (⟨d+s,by omega⟩ : Fin 10) (by change 1≤d+s; omega)

private theorem coupled_rules (k : Nat) (hk : k≤24) (he : k%2=0)
    (s : Nat) (hs : s≤1) :
    Query22CoupledTwelveRules.Rules
      (fun i d => A (i+k) (d+s)) (fun i d => L (i+k) (d+s))
      (fun i d => H (i+k) (d+s)) := by
  refine ⟨local_rules k hk he s (by omega),?_⟩
  have heq : ∀ d : Nat, d+(s+2)=d+2+s := by
    intro d
    omega
  simpa only [heq] using local_rules k hk he (s+2) (by omega)

private theorem twenty_four_rules (k : Nat) (hk : k≤12) (he : k%2=0)
    (s : Nat) (hs : s≤1) :
    Query22TwoLapTwentyFourRules.Rules
      (fun i d => A (i+k) (d+s)) (fun i d => L (i+k) (d+s))
      (fun i d => H (i+k) (d+s)) := by
  refine ⟨coupled_rules k (by omega) he s hs,?_,?_⟩
  · have htime : ∀ i : Nat, i+(k+10)=i+10+k := by
      intro i
      omega
    simpa only [htime] using coupled_rules (k+10) (by omega) (by omega) s hs
  · have htime : ∀ i : Nat, i+(k+12)=i+12+k := by
      intro i
      omega
    simpa only [htime] using coupled_rules (k+12) (by omega) (by omega) s hs

private theorem ninth_rules (k : Nat) (hk : k≤12) (he : k%2=0) :
    Query22NinthDepthRules.Rules
      (fun i d => A (i+k) d) (fun i d => L (i+k) d)
      (fun i d => H (i+k) d) := by
  refine ⟨?_,twenty_four_rules k hk he 1 (by decide)⟩
  simpa only [Nat.add_zero] using twenty_four_rules k hk he 0 (by decide)

theorem saved_bounds (i : Nat) (hi : i≤34) (d : Nat) :
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1 :=
  all_bounds i hi d

theorem saved_rules : Query22ThirdObservedLapNinthRules.Rules A L H := by
  refine ⟨?_,ninth_rules 12 (by decide) (by decide)⟩
  simpa only [Nat.add_zero] using ninth_rules 0 (by decide) (by decide)

theorem saved_values : Query22ThirdObservedLapNinthRules.Values A := by
  unfold Query22ThirdObservedLapNinthRules.Values
  constructor
  · unfold Query22TwoLapFiniteModel.Values
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold Query22TwoLapFiniteModel.Values
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem saved_inlets : Query22ThirdObservedLapNinthRules.Inlets L := by
  unfold Query22ThirdObservedLapNinthRules.Inlets
  constructor
  · unfold Query22TwoLapFiniteModel.Inlets
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  · unfold Query22TwoLapFiniteModel.Inlets
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem exists_stencil_model :
    ∃ a l h : Nat → Nat → Nat,
      Query22ThirdObservedLapNinthRules.Rules a l h ∧
      Query22ThirdObservedLapNinthRules.Values a ∧
      Query22ThirdObservedLapNinthRules.Inlets l := by
  exact ⟨A,L,H,saved_rules,saved_values,saved_inlets⟩

theorem not_local_exclusion :
    ¬ (∀ a l h : Nat → Nat → Nat,
      Query22ThirdObservedLapNinthRules.Rules a l h →
      Query22ThirdObservedLapNinthRules.Values a →
      Query22ThirdObservedLapNinthRules.Inlets l → False) := by
  intro excluded
  exact excluded A L H saved_rules saved_values saved_inlets

#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel.saved_bounds
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel.saved_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel.saved_values
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel.saved_inlets
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel.exists_stencil_model
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel.not_local_exclusion
end UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel
