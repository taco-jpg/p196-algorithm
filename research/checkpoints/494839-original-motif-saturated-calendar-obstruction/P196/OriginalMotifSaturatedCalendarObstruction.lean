import P196.OriginalMotifScalarFiniteReturn
import P196.OriginalMotifSaturatedAlternation
import P196.OriginalMotifSaturatedPhysicalColumns

/-! Source-only all-period exclusion of the saturated scalar cap budget.
The qualified finite-return theorem supplies the periodic legal path and
preserves its exact growth prefix. No shorter actual period or uniqueness
of backward reconstruction is assumed. Native verification is pending. -/
namespace P196.OriginalMotifSaturatedCalendarObstruction
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarFiniteReturn
open P196.OriginalMotifSaturatedAlternation
open P196.OriginalMotifSaturatedPhysicalColumns
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem alternating_pairs (g : Nat → Nat)
    (h : ∀ t, g t + g (t+1) = 1) (hzero : g 0 = 0) :
    ∀ r, g (2*r) = 0 ∧ g (2*r+1) = 1 := by
  intro r
  induction r with
  | zero =>
    have h0 := h 0
    exact ⟨hzero, by omega⟩
  | succ r ih =>
    have h1 := h (2*r+1)
    have h2 := h (2*r+2)
    have hi1 : 2*r+1+1 = 2*r+2 := by omega
    rw [hi1] at h1
    have hn : 2*(r+1) = 2*r+2 := by omega
    rw [hn]
    constructor <;> omega

/-- Either starting phase of an infinite alternating legal growth clock
reduces to the actual flat/growth packed-column contradiction. -/
theorem scalar_legal_neighbor_alternation_impossible
    (S : Nat) (x y d g : Nat → Nat) (hS : 0 < S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (halt : ∀ t, g t + g (t+1) = 1) :
    False := by
  by_cases hz : g 0 = 0
  · have hp := alternating_pairs g halt hz
    exact scalar_legal_alternating_impossible S x y d g hS h
      (fun r => (hp r).1) (fun r => (hp r).2)
  · have hzero : g 1 = 0 := by
      have ht := halt 0
      omega
    let X := fun t => x (t+1)
    let Y := fun t => y (t+1)
    let D := fun t => d (t+1)
    let G := fun t => g (t+1)
    have hs : ∀ t, LegalScalarBoundary S (X t) (Y t) (D t)
        (X (t+1)) (Y (t+1)) (D (t+1)) (G t) := by
      intro t
      exact h (t+1)
    have ha : ∀ t, G t + G (t+1) = 1 := by
      intro t
      exact halt (t+1)
    have hp := alternating_pairs G ha hzero
    exact scalar_legal_alternating_impossible S X Y D G hS hs
      (fun r => (hp r).1) (fun r => (hp r).2)

/-- Every positive finite returned legal scalar calendar excludes p=2G,
where G is exactly its supplied growth sum grownMiddle g 3 p - 3.
Only the supplied segment is repeated; its original growth budget is
preserved by the qualified periodic-prefix theorem. -/
theorem scalar_legal_finite_return_not_saturated
    (S p : Nat) (x y d g : Nat → Nat)
    (hS : 0 < S) (hp : 0 < p)
    (h : ∀ j, j < p →
      LegalScalarBoundary S (x j) (y j) (d j)
        (x (j+1)) (y (j+1)) (d (j+1)) (g j))
    (hx : x p = x 0) (hy : y p = y 0) (hd : d p = d 0) :
    p ≠ 2 * (grownMiddle g 3 p - 3) := by
  intro hsaturated
  let X := fun t => x (t%p)
  let Y := fun t => y (t%p)
  let D := fun t => d (t%p)
  let G := fun t => g (t%p)
  have he : ∀ t, LegalScalarBoundary S (X t) (Y t) (D t)
      (X (t+1)) (Y (t+1)) (D (t+1)) (G t) :=
    scalar_legal_finite_return_periodic S p x y d g hp h hx hy hd
  have hX : X p = X 0 := by
    simp only [X, Nat.mod_self, Nat.zero_mod]
  have hY : Y p = Y 0 := by
    simp only [Y, Nat.mod_self, Nat.zero_mod]
  have hD : D p = D 0 := by
    simp only [D, Nat.mod_self, Nat.zero_mod]
  have hprefix : grownMiddle G 3 p = grownMiddle g 3 p :=
    grownMiddle_periodic_prefix g 3 p p (Nat.le_refl p)
  have hbudget : p = 2 * (grownMiddle G 3 p - 3) := by
    rw [hprefix]
    exact hsaturated
  have hcycle := scalar_legal_saturated_alternates S p X Y D G
    hS hp he hX hY hD hbudget
  have halt : ∀ t, G t + G (t+1) = 1 := by
    intro t
    have ht := hcycle (t%p) (Nat.mod_lt t hp)
    simpa only [G, Nat.mod_mod, Nat.mod_add_mod] using ht
  exact scalar_legal_neighbor_alternation_impossible S X Y D G hS he halt

#print axioms scalar_legal_neighbor_alternation_impossible
#print axioms scalar_legal_finite_return_not_saturated
end P196.OriginalMotifSaturatedCalendarObstruction
