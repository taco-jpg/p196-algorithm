import P196.X07AdaptiveZeros.FrontTripleModel
import P196.X07AdaptiveZeros.FrontPairOptimal

/-! The established 17/7 two-cell extremal cycle cannot retain a coherent
third outside coefficient. A five-edge fragment already contradicts the
computed inlet into the second coefficient. No global improved rate or
ordinary family nonreturn is inferred from this single-cycle exclusion. -/
namespace X07AdaptiveZeros.FrontTripleCycle
open FrontPairOptimal

theorem critical_reset (t u : Nat) (he : (t+u)/10=0) :
    frontThirdStep 0 9 18 t u=16 := by
  simp [frontThirdStep,he]

theorem critical_after_reset (u : Nat) (hu : u≤1) :
    12≤frontThirdStep 0 1 9 16 u ∧ frontThirdStep 0 1 9 16 u≤13 := by
  have h : u=0 ∨ u=1 := by omega
  rcases h with rfl|rfl <;> decide

theorem critical_next_range (t u : Nat) (ht : 12≤t) (ht' : t≤13)
    (hu : u≤1) :
    4≤frontThirdStep 0 3 9 t u ∧ frontThirdStep 0 3 9 t u≤7 := by
  have h : t=12 ∨ t=13 := by omega
  have h' : u=0 ∨ u=1 := by omega
  rcases h with rfl|rfl <;> rcases h' with rfl|rfl <;> decide

theorem critical_overflow_range (t u : Nat) (ht : 4≤t) (ht' : t≤7)
    (hu : u≤1) :
    13≤frontThirdStep 1 7 9 t u ∧ frontThirdStep 1 7 9 t u≤16 := by
  have h : t=4 ∨ t=5 ∨ t=6 ∨ t=7 := by omega
  have h' : u=0 ∨ u=1 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> rcases h' with rfl|rfl <;> decide

/-- Only four updates and the fifth incoming carry are needed. The
third coordinate need not be periodic, and no initial value is assumed. -/
theorem no_critical_five_edge_lift (t u : Nat → Nat)
    (hu : ∀ i, i<4 → u i≤1)
    (hc : ∀ i, i<5 → (t i+u i)/10=(FrontPairOptimal.controlAt (i+4)).2)
    (hs : ∀ i, i<4 → t (i+1)=
      frontThirdStep (growthAt (i+4))
        (stateAt (i+4)).2.1 (stateAt (i+4)).2.2 (t i) (u i)) : False := by
  have hc0 : (t 0+u 0)/10=0 := hc 0 (by decide)
  have h0 : t 1=frontThirdStep 0 9 18 (t 0) (u 0) := hs 0 (by decide)
  have ht1 : t 1=16 := h0.trans (critical_reset _ _ hc0)
  have h1 : t 2=frontThirdStep 0 1 9 (t 1) (u 1) := hs 1 (by decide)
  rw [ht1] at h1
  have ht2 := critical_after_reset (u 1) (hu 1 (by decide))
  rw [←h1] at ht2
  have h2 : t 3=frontThirdStep 0 3 9 (t 2) (u 2) := hs 2 (by decide)
  have ht3 := critical_next_range (t 2) (u 2) ht2.1 ht2.2 (hu 2 (by decide))
  rw [←h2] at ht3
  have h3 : t 4=frontThirdStep 1 7 9 (t 3) (u 3) := hs 3 (by decide)
  have ht4 := critical_overflow_range (t 3) (u 3) ht3.1 ht3.2 (hu 3 (by decide))
  rw [←h3] at ht4
  have hc4 : (t 4+u 4)/10=0 := hc 4 (by decide)
  omega

/-- Even one traversal of the named two-cell cycle has no third-cell lift.
This also excludes every periodic multiple traversal of that same cycle. -/
theorem no_critical_cycle_third_lift (t u : Nat → Nat)
    (hu : ∀ i, i<27 → u i≤1)
    (hc : ∀ i, i<27 → (t i+u i)/10=(FrontPairOptimal.controlAt i).2)
    (hs : ∀ i, i<27 → t (i+1)=
      frontThirdStep (growthAt i) (stateAt i).2.1 (stateAt i).2.2 (t i) (u i)) :
    False := by
  apply no_critical_five_edge_lift (fun i => t (i+4)) (fun i => u (i+4))
  · intro i hi
    exact hu (i+4) (by omega)
  · intro i hi
    exact hc (i+4) (by omega)
  · intro i hi
    simpa only [show i+1+4=i+4+1 by omega] using hs (i+4) (by omega)

#print axioms critical_reset
#print axioms critical_after_reset
#print axioms critical_next_range
#print axioms critical_overflow_range
#print axioms no_critical_five_edge_lift
#print axioms no_critical_cycle_third_lift
end X07AdaptiveZeros.FrontTripleCycle
