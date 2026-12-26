import P196.UniformSixRelaxationProbe.Query22ThirdObservedLapNinthFiniteModel
import P196.UniformSixRelaxationProbe.Query22PeriodicTwelveRules

/-! A positive period12 Ninth-depth construction from the same saved finite model.
Phase0 uses saved row12; phases1..11 use their own saved rows and ports.
Only the output coefficient identity A13=A1 closes the seam. No carry identity
between original laps is assumed. The accepted repetition API is reused for the
base strip and its depth-one shift. This supplies no physical spatial completion. -/
namespace UniformSixRelaxationProbe.Query22ThirdObservedLapNinthPeriodicModel
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def representative (i : Nat) : Nat := if i=0 then 12 else i

private def rotate (F : Nat → Nat → Nat) (i d : Nat) : Nat :=
  F (representative i) d

def cyclicA : Nat → Nat → Nat := rotate Query22ThirdObservedLapNinthFiniteModel.A
def cyclicL : Nat → Nat → Nat := rotate Query22ThirdObservedLapNinthFiniteModel.L
def cyclicH : Nat → Nat → Nat := rotate Query22ThirdObservedLapNinthFiniteModel.H

def A : Nat → Nat → Nat := Query22PeriodicTwelveRules.repeat12 cyclicA
def L : Nat → Nat → Nat := Query22PeriodicTwelveRules.repeat12 cyclicL
def H : Nat → Nat → Nat := Query22PeriodicTwelveRules.repeat12 cyclicH

def InfiniteNinthRules (a l h : Nat → Nat → Nat) : Prop :=
  (∀ i d, a i d≤18 ∧ l i d≤1 ∧ h i d≤1) ∧
    Query22PeriodicTwelveRules.InfiniteRules a l h ∧
    Query22PeriodicTwelveRules.InfiniteRules
      (fun i d => a i (d+1)) (fun i d => l i (d+1))
      (fun i d => h i (d+1))

private theorem checked_boundary :
    ∀ d : Fin 10, 1≤d.val →
      Query22ThirdObservedLapNinthFiniteModel.A 13 d.val =
        Query22ThirdObservedLapNinthFiniteModel.A 1 d.val := by
  decide +kernel

private theorem boundary (d : Nat) (hd : 1≤d) (hd9 : d≤9) :
    Query22ThirdObservedLapNinthFiniteModel.A 13 d =
      Query22ThirdObservedLapNinthFiniteModel.A 1 d :=
  checked_boundary (⟨d,by omega⟩ : Fin 10) (by change 1≤d; exact hd)

private theorem representative_bound (i : Nat) (hi : i≤11) :
    representative i≤12 := by
  by_cases hz : i=0
  · simp [representative,hz]
  · simpa only [representative,if_neg hz] using
      (Nat.le_trans hi (by decide : 11≤12))

private theorem representative_parity (i : Nat) :
    (representative i)%2=i%2 := by
  by_cases hz : i=0 <;> simp [representative,hz]

private theorem rotate_successor (a : Nat → Nat → Nat)
    (close : ∀ d, 1≤d → d≤8 → a 13 d=a 1 d)
    (i : Nat) (hi : i≤11) (d : Nat) (hd : 1≤d) (hd8 : d≤8) :
    rotate a ((i+1)%12) d=a (representative i+1) d := by
  by_cases hz : i=0
  · subst i
    change a 1 d=a 13 d
    exact (close d hd hd8).symm
  · by_cases hl : i=11
    · subst i
      rfl
    · have hm : (i+1)%12=i+1 := Nat.mod_eq_of_lt (by omega)
      have hn : i+1≠0 := by omega
      simp only [rotate,hm,representative,if_neg hz,if_neg hn]

private theorem rotated_rules {a l h : Nat → Nat → Nat}
    (r : Query22TwoLapTwentyFourRules.Rules a l h)
    (close : ∀ d, 1≤d → d≤8 → a 13 d=a 1 d) :
    Query22PeriodicTwelveRules.Rules (rotate a) (rotate l) (rotate h) := by
  refine
    { coefficient_bounds := ?_
      inlet_bounds := ?_
      high_bounds := ?_
      low := ?_
      high := ?_
      even := ?_
      odd := ?_ }
  · intro i hi d _hd _hd9
    exact (r.bounds (representative i)
      (by have hh := representative_bound i hi; omega) d).1
  · intro i hi d _hd _hd8
    exact (r.bounds (representative i)
      (by have hh := representative_bound i hi; omega) d).2.1
  · intro i hi d _hd8
    exact (r.bounds (representative i)
      (by have hh := representative_bound i hi; omega) d).2.2
  · intro i hi d hd hd7
    exact r.low (representative i)
      (by have hh := representative_bound i hi; omega) d hd hd7
  · intro i hi d hd hd8
    exact r.high (representative i)
      (by have hh := representative_bound i hi; omega) d hd hd8
  · intro i hi he d hd hd8
    rw [rotate_successor a close i hi d hd hd8]
    have hp : (representative i)%2=0 := by
      rw [representative_parity]
      exact he
    exact r.even (representative i)
      (by have hh := representative_bound i hi; omega) hp d hd hd8
  · intro i hi ho d hd hd8
    rw [rotate_successor a close i hi d hd hd8]
    have hp : (representative i)%2=1 := by
      rw [representative_parity]
      exact ho
    exact r.odd (representative i)
      (by have hh := representative_bound i hi; omega) hp d hd hd8

private theorem cyclic_values : Query22PeriodicTwelveRules.Values cyclicA := by
  have h := Query22ThirdObservedLapNinthFiniteModel.saved_values.1
  intro i d
  rcases i with ⟨i,hi⟩
  rcases d with ⟨d,hd⟩
  have hi_cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  have hd_cases : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hd_cases with rfl | rfl | rfl
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem cyclic_inlets : Query22PeriodicTwelveRules.Inlets cyclicL := by
  have h := Query22ThirdObservedLapNinthFiniteModel.saved_inlets.1
  intro i d
  rcases i with ⟨i,hi⟩
  rcases d with ⟨d,hd⟩
  have hi_cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  have hd_cases : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hd_cases with rfl | rfl | rfl
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem saved_rules :
    Query22PeriodicTwelveRules.Rules cyclicA cyclicL cyclicH ∧
    Query22PeriodicTwelveRules.Rules
      (fun i d => cyclicA i (d+1)) (fun i d => cyclicL i (d+1))
      (fun i d => cyclicH i (d+1)) := by
  constructor
  · exact rotated_rules Query22ThirdObservedLapNinthFiniteModel.saved_rules.current.base
      (by intro d hd hd8; exact boundary d hd (by omega))
  · exact rotated_rules Query22ThirdObservedLapNinthFiniteModel.saved_rules.current.inner
      (by intro d hd hd8; exact boundary (d+1) (by omega) (by omega))

theorem saved_values : Query22PeriodicTwelveRules.Values cyclicA := cyclic_values

theorem saved_inlets : Query22PeriodicTwelveRules.Inlets cyclicL := cyclic_inlets

theorem infinite_time_fixed_depth :
    InfiniteNinthRules A L H ∧
    Query22PeriodicTwelveRules.InfiniteValues A ∧
    Query22PeriodicTwelveRules.InfiniteInlets L ∧
    Query22PeriodicTwelveRules.Periodic12 A ∧
    Query22PeriodicTwelveRules.Periodic12 L ∧
    Query22PeriodicTwelveRules.Periodic12 H := by
  refine ⟨⟨?_,Query22PeriodicTwelveRules.repeated_rules _ _ _ saved_rules.1,
    Query22PeriodicTwelveRules.repeated_rules _ _ _ saved_rules.2⟩,
    Query22PeriodicTwelveRules.repeated_values _ saved_values,
    Query22PeriodicTwelveRules.repeated_inlets _ saved_inlets,
    Query22PeriodicTwelveRules.repeat12_periodic cyclicA,
    Query22PeriodicTwelveRules.repeat12_periodic cyclicL,
    Query22PeriodicTwelveRules.repeat12_periodic cyclicH⟩
  intro i d
  exact Query22ThirdObservedLapNinthFiniteModel.saved_bounds
    (representative (i%12))
    (by have hh := representative_bound (i%12) (by omega); omega) d

theorem exists_periodic_strip :
    ∃ a l h : Nat → Nat → Nat,
      InfiniteNinthRules a l h ∧
      Query22PeriodicTwelveRules.InfiniteValues a ∧
      Query22PeriodicTwelveRules.InfiniteInlets l ∧
      Query22PeriodicTwelveRules.Periodic12 a ∧
      Query22PeriodicTwelveRules.Periodic12 l ∧
      Query22PeriodicTwelveRules.Periodic12 h := by
  exact ⟨A,L,H,infinite_time_fixed_depth⟩

theorem not_infinite_time_exclusion :
    ¬ (∀ a l h : Nat → Nat → Nat,
      InfiniteNinthRules a l h →
      Query22PeriodicTwelveRules.InfiniteValues a →
      Query22PeriodicTwelveRules.InfiniteInlets l → False) := by
  intro excluded
  exact excluded A L H infinite_time_fixed_depth.1
    infinite_time_fixed_depth.2.1 infinite_time_fixed_depth.2.2.1

#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthPeriodicModel.saved_rules
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthPeriodicModel.saved_values
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthPeriodicModel.saved_inlets
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthPeriodicModel.infinite_time_fixed_depth
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthPeriodicModel.exists_periodic_strip
#print axioms UniformSixRelaxationProbe.Query22ThirdObservedLapNinthPeriodicModel.not_infinite_time_exclusion
end UniformSixRelaxationProbe.Query22ThirdObservedLapNinthPeriodicModel
