import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
Finite inverse certificate for the existing neutral Route grammar under
one overflowing ordinary addition.  The four entries are the existing
Route phase, the preceding source coefficient, and the actual low/high
carry ports.  This is a constraint on one inverse step, not a new Route
grammar or an assertion of arbitrary complete-word realizability.
-/
namespace X07AdaptiveZeros.RegularInverseLanguage
open N152CarrySeparation.NeutralRunInverse

def routeOverflowStates : List (Nat × Nat × Nat × Nat) :=
  [(1,9,1,0),(2,4,0,0),(2,4,0,1),(3,9,0,1),(0,14,1,0),(0,14,1,1)]

def RouteOverflowState (s p l h : Nat) : Prop :=
  (s,p,l,h) ∈ routeOverflowStates

theorem route_cons_cases (s t x : Nat) (A : List Nat)
    (hr : Route s (x::A) t) :
    (x=9 ∧ canHold s ∧ Route s A t) ∨
      (x=tile s ∧ Route (tick s) A t) := by
  cases hr with
  | hold hs r => exact Or.inl ⟨rfl,hs,r⟩
  | move r => exact Or.inr ⟨rfl,r⟩

theorem route_coefficient_ge_four {s t : Nat} {A : List Nat}
    (hr : Route s A t) : ∀ x, x∈A → 4≤x := by
  intro x hx
  have hh := N152CarrySeparation.NeutralEvenBarrier.route_alphabet hr x hx
  omega

private theorem route_overflow_hold_finite :
    ∀ z ∈ routeOverflowStates, ∀ x ∈ List.range 19, ∀ k ∈ [0,1],
      canHold z.1 → z.2.2.2=(x+k)/10 →
      (x+z.2.2.1)%10+(z.2.1+z.2.2.2)%10=9 →
      0<x ∧ (z.1,x,(x+z.2.2.1)/10,k) ∈ routeOverflowStates := by
  unfold canHold
  decide

private theorem route_overflow_move_finite :
    ∀ z ∈ routeOverflowStates, ∀ x ∈ List.range 19, ∀ k ∈ [0,1],
      z.2.2.2=(x+k)/10 →
      (x+z.2.2.1)%10+(z.2.1+z.2.2.2)%10=tile z.1 →
      0<x ∧ (tick z.1,x,(x+z.2.2.1)/10,k) ∈ routeOverflowStates := by
  decide

theorem route_overflow_start : RouteOverflowState 1 9 1 0 := by
  unfold RouteOverflowState
  decide

theorem route_overflow_hold (s p l h x k : Nat)
    (hz : RouteOverflowState s p l h) (hx : x≤18) (hk : k≤1)
    (hs : canHold s) (hh : h=(x+k)/10)
    (he : (x+l)%10+(p+h)%10=9) :
    0<x ∧ RouteOverflowState s x ((x+l)/10) k := by
  exact route_overflow_hold_finite (s,p,l,h) hz x (by simp; omega)
    k (by simp; omega) hs hh he

theorem route_overflow_move (s p l h x k : Nat)
    (hz : RouteOverflowState s p l h) (hx : x≤18) (hk : k≤1)
    (hh : h=(x+k)/10)
    (he : (x+l)%10+(p+h)%10=tile s) :
    0<x ∧ RouteOverflowState (tick s) x ((x+l)/10) k := by
  exact route_overflow_move_finite (s,p,l,h) hz x (by simp; omega)
    k (by simp; omega) hh he

/-- The two permitted regular-family Route endpoints have only positive
central inverse coefficients.  Actual carry coherence is retained in hh. -/
theorem route_overflow_centre (s p l h x k : Nat)
    (hz : RouteOverflowState s p l h) (hx : x≤18) (hk : k≤1)
    (hh : h=(x+k)/10)
    (he : (s=1 ∧ (x+l)%10+(p+h)%10=14) ∨
      (s=2 ∧ (x+l)%10+(p+h)%10=13)) :
    x=4 ∨ x=9 ∨ x=18 := by
  simp only [RouteOverflowState,routeOverflowStates,List.mem_cons,
    List.mem_nil_iff,or_false,Prod.mk.injEq] at hz
  rcases hz with hz|hz|hz|hz|hz|hz <;> rcases he with he|he <;> omega

#print axioms route_overflow_start
#print axioms route_cons_cases
#print axioms route_coefficient_ge_four
#print axioms route_overflow_hold
#print axioms route_overflow_move
#print axioms route_overflow_centre
end X07AdaptiveZeros.RegularInverseLanguage
