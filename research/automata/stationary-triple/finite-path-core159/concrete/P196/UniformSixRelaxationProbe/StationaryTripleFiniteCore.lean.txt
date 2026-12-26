import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks
import P196.DeletionRankFiniteDirectional

/-! Original stationary Step paths enter the retained IDs only after the
complete computed-row checks and directional rank bounds are supplied.
The phase family can start at any phase and need only advance along the
actual finite horizon. Both endpoint encodings of every actual edge are
proved in range before using the total index. No cyclic continuation,
fabricated prefix, or physical-column margin is introduced. -/
namespace UniformSixRelaxationProbe.StationaryTripleFiniteCore

open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryTripleRankChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Total notation only. Actual edge endpoints are separately shown in range. -/
def pathIndex (p : Nat → Phase) (a : Nat → Row) (t : Nat) : Fin count :=
  ⟨encode (p t) (project (a t)) % count, Nat.mod_lt _ (by decide)⟩

-- The existing cycle module's phase_succ is private. This local arithmetic
-- transport exposes no new mathematical endpoint.
private theorem phase_successor (t : Nat) : phase (t+1) = next (phase t) := by
  apply Fin.eq_of_val_eq
  change (t+1)%6 = (t%6+1)%6
  simp only [Nat.add_mod,Nat.mod_mod]

private theorem step_index_values (p : Nat → Phase) (a : Nat → Row) (t : Nat)
    (hp : p (t+1) = next (p t))
    (h : Step (p t) (a t) (a (t+1))) :
    (pathIndex p a t).val = encode (p t) (project (a t)) ∧
    (pathIndex p a (t+1)).val = encode (next (p t)) (project (a (t+1))) := by
  have hb := original_step_encoded_bounds (p t) (a t) (a (t+1)) h
  constructor
  · change encode (p t) (project (a t)) % 82308 =
      encode (p t) (project (a t))
    exact Nat.mod_eq_of_lt hb.1
  · change encode (p (t+1)) (project (a (t+1))) % 82308 =
      encode (next (p t)) (project (a (t+1)))
    rw [hp]
    exact Nat.mod_eq_of_lt hb.2

/-- The same original source and target use their own complete computed row
and both original encoding bounds, for any coherent adjacent phases. -/
theorem step_rank_clauses
    (hchecked : ∀ u : Fin count, rowCheck u.val = true)
    (p : Nat → Phase) (a : Nat → Row) (t : Nat)
    (hp : p (t+1) = next (p t))
    (h : Step (p t) (a t) (a (t+1))) :
    (0 < rank (pathIndex p a t) → removedOut (pathIndex p a t) = true →
      0 < rank (pathIndex p a (t+1)) ∧
        rank (pathIndex p a (t+1)) < rank (pathIndex p a t)) ∧
    (0 < rank (pathIndex p a (t+1)) → removedOut (pathIndex p a (t+1)) = false →
      0 < rank (pathIndex p a t) ∧
        rank (pathIndex p a t) < rank (pathIndex p a (t+1))) := by
  obtain ⟨hs,ht⟩ := step_index_values p a t hp h
  obtain ⟨hrow,hmem⟩ := original_step_computedRow (p t) (a t) (a (t+1)) h
  apply computed_edge_rank (pathIndex p a t) (pathIndex p a (t+1))
    (successors (p t) (project (a t)))
  · simpa only [hs] using hrow
  · simpa only [ht] using hmem
  · exact hchecked (pathIndex p a t)

/-- Conditional on the complete rank checks, finite original Step paths
have certified rank zero after two incoming and six outgoing steps. -/
theorem finite_phase_path_rank_zero
    (hchecked : ∀ u : Fin count, rowCheck u.val = true)
    (hleftRank : ∀ u : Fin count, removedOut u = false → rank u ≤ 2)
    (hrightRank : ∀ u : Fin count, removedOut u = true → rank u ≤ 6)
    (T : Nat) (p : Nat → Phase)
    (hp : ∀ s, s < T → p (s+1) = next (p s))
    (a : Nat → Row)
    (hstep : ∀ s, s < T → Step (p s) (a s) (a (s+1)))
    (t : Nat) (left : 2 ≤ t) (right : t+6 ≤ T) :
    rank (pathIndex p a t) = 0 := by
  apply P196.DeletionRank.rank_zero_in_asymmetric_finite_interior
    T 2 6 (fun s => rank (pathIndex p a s)) (fun s => removedOut (pathIndex p a s))
  · intro s hs
    exact step_rank_clauses hchecked p a s (hp s hs) (hstep s hs)
  · intro s _ ho
    exact hleftRank (pathIndex p a s) ho
  · intro s _ ho
    exact hrightRank (pathIndex p a s) ho
  · exact left
  · exact right

/-- Membership is equality with an actual retained literal ID, not merely
zero in an unchecked raw-rank array. The original row's encoding is retained.
Only phase coherence and Step on the stated finite horizon are assumed. -/
theorem finite_phase_path_core_id
    (hchecked : ∀ u : Fin count, rowCheck u.val = true)
    (hleftRank : ∀ u : Fin count, removedOut u = false → rank u ≤ 2)
    (hrightRank : ∀ u : Fin count, removedOut u = true → rank u ≤ 6)
    (T : Nat) (p : Nat → Phase)
    (hp : ∀ s, s < T → p (s+1) = next (p s))
    (a : Nat → Row)
    (hstep : ∀ s, s < T → Step (p s) (a s) (a (s+1)))
    (t : Nat) (left : 2 ≤ t) (right : t+6 ≤ T) :
    ∃ j : Fin coreCount, coreId j = encode (p t) (project (a t)) := by
  have hz := finite_phase_path_rank_zero
    hchecked hleftRank hrightRank T p hp a hstep t left right
  obtain ⟨j,hj⟩ := zero_cover (pathIndex p a t) hz
  have hv := congrArg Fin.val hj
  change coreId j = (pathIndex p a t).val at hv
  have ht : t < T := by omega
  have hid := (step_index_values p a t (hp t ht) (hstep t ht)).1
  exact ⟨j,hv.trans hid⟩

/-- Standard phase indexing is a specialization of the arbitrary-phase path. -/
theorem finite_path_rank_zero
    (hchecked : ∀ u : Fin count, rowCheck u.val = true)
    (hleftRank : ∀ u : Fin count, removedOut u = false → rank u ≤ 2)
    (hrightRank : ∀ u : Fin count, removedOut u = true → rank u ≤ 6)
    (T : Nat) (a : Nat → Row)
    (hstep : ∀ s, s < T → Step (phase s) (a s) (a (s+1)))
    (t : Nat) (left : 2 ≤ t) (right : t+6 ≤ T) :
    rank (pathIndex phase a t) = 0 :=
  finite_phase_path_rank_zero hchecked hleftRank hrightRank T phase
    (fun s _ => phase_successor s) a hstep t left right

/-- Standard phase indexing, with no assumption of cyclic continuation. -/
theorem finite_path_core_id
    (hchecked : ∀ u : Fin count, rowCheck u.val = true)
    (hleftRank : ∀ u : Fin count, removedOut u = false → rank u ≤ 2)
    (hrightRank : ∀ u : Fin count, removedOut u = true → rank u ≤ 6)
    (T : Nat) (a : Nat → Row)
    (hstep : ∀ s, s < T → Step (phase s) (a s) (a (s+1)))
    (t : Nat) (left : 2 ≤ t) (right : t+6 ≤ T) :
    ∃ j : Fin coreCount, coreId j = encode (phase t) (project (a t)) :=
  finite_phase_path_core_id hchecked hleftRank hrightRank T phase
    (fun s _ => phase_successor s) a hstep t left right

#print axioms step_rank_clauses
#print axioms finite_phase_path_rank_zero
#print axioms finite_phase_path_core_id
#print axioms finite_path_rank_zero
#print axioms finite_path_core_id
end UniformSixRelaxationProbe.StationaryTripleFiniteCore
