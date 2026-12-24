import P196.X07AdaptiveZeros.OuterThreeCycle
import P196.Sprint.Agent02.W3Final
import P196.Sprint.Agent03.EnrichedNoGain

/-!
The existing width-three forward-closure certificate already contains both
the phase-sixteen prefix [8,10,10] and the four-step cycle in OuterThreeCycle.
Its established strong-connectivity theorem supplies the entry path. No
new breadth-first search, reachability relation, or temporal lift is used.

This concerns the prefix relaxation with an independently allowed binary
carry at the third-column boundary. It does not assert that one ordinary
decimal trajectory realizes the path, or that seed 196 reaches the cycle.
The identification of [8,10,10] with an actual X07 phase is separate.
-/

namespace X07AdaptiveZeros.OuterThreeReachable

open SevenColumnProjection
open Agent124.CodeCert Agent124.FwdW3
open Sprint.Agent03
open X07AdaptiveZeros.OuterThreeCycle

def phase16Prefix : List Nat := [8,10,10]

private theorem initial_and_cycle_membership :
    (lookupC fset 9947).isSome = true ∧
    (lookupC fset 7325).isSome = true := by
  decide

private theorem initial_and_cycle_codes :
    decode 9947 = phase16Prefix ∧ decode 7325 = p0 := by
  decide

/-- The entry path is supplied by the existing checked strong-connectivity
certificate, specialized to the two listed words. -/
theorem phase16_reaches_cycle : Reach phase16Prefix p0 := by
  have hclosed : Sprint.Agent02.ClosedK 3 (Reach phase16Prefix) := by
    intro w hw _ _ e he
    exact Reach.step e (by omega) hw
  have hstart : Reach phase16Prefix (decode 9947) := by
    rw [initial_and_cycle_codes.1]
    exact Reach.refl
  have h := Sprint.Agent02.W3.fset_connected
    (c₁ := 9947) (c₂ := 7325) hclosed
    initial_and_cycle_membership.1 initial_and_cycle_membership.2 hstart
  rwa [initial_and_cycle_codes.2] at h

/-- All four cycle vertices belong to the least prefix domain reachable
from [8,10,10] when both boundary carries remain admissible. -/
theorem phase16_reaches_cycle_states :
    Reach phase16Prefix p0 ∧ Reach phase16Prefix p1 ∧
    Reach phase16Prefix p2 ∧ Reach phase16Prefix p3 := by
  have h0 := phase16_reaches_cycle
  have h1 := Reach.step 1 (by decide) h0
  rw [three_cycle_forward.1] at h1
  have h2 := Reach.step 0 (by decide) h1
  rw [three_cycle_forward.2.1] at h2
  have h3 := Reach.step 0 (by decide) h2
  rw [three_cycle_forward.2.2.1] at h3
  exact ⟨h0,h1,h2,h3⟩

/-- Restricting a signed three-prefix potential inequality to this initial
reachable domain does not improve the four-steps-per-overflow coefficient.
The four edge identities and their growth values are reused unchanged. -/
theorem reachable_three_prefix_potential_rate_lower_bound
    (weight allowance : Int) (H : List Nat → Int)
    (hbound : ∀ s e, Reach phase16Prefix s → PrefixOK s → e ≤ 1 →
      H (forwardPrefix s e) + weight ≤
        H s + allowance * ((highDigits s e).1 : Int)) :
    4 * weight ≤ allowance := by
  have h0 := hbound p0 1 phase16_reaches_cycle_states.1
    cycle_domains.1 (by decide)
  have h1 := hbound p1 0 phase16_reaches_cycle_states.2.1
    cycle_domains.2.1 (by decide)
  have h2 := hbound p2 0 phase16_reaches_cycle_states.2.2.1
    cycle_domains.2.2.1 (by decide)
  have h3 := hbound p3 0 phase16_reaches_cycle_states.2.2.2
    cycle_domains.2.2.2 (by decide)
  rw [three_cycle_forward.1,three_cycle_overflows.1] at h0
  rw [three_cycle_forward.2.1,three_cycle_overflows.2.1] at h1
  rw [three_cycle_forward.2.2.1,three_cycle_overflows.2.2.1] at h2
  rw [three_cycle_forward.2.2.2,three_cycle_overflows.2.2.2] at h3
  simp only [Int.natCast_zero,Int.natCast_one,Int.mul_zero,Int.mul_one,
    Int.add_zero] at h0 h1 h2 h3
  omega

theorem no_stronger_reachable_three_prefix_coefficient
    (allowance : Int) (H : List Nat → Int) (hlt : allowance < 4) :
    ¬ (∀ s e, Reach phase16Prefix s → PrefixOK s → e ≤ 1 →
      H (forwardPrefix s e) + 1 ≤
        H s + allowance * ((highDigits s e).1 : Int)) := by
  intro h
  have hb := reachable_three_prefix_potential_rate_lower_bound 1 allowance H h
  omega

#print axioms phase16_reaches_cycle
#print axioms phase16_reaches_cycle_states
#print axioms reachable_three_prefix_potential_rate_lower_bound
#print axioms no_stronger_reachable_three_prefix_coefficient

end X07AdaptiveZeros.OuterThreeReachable
