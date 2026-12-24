import P196.UniformHeadZeroCut.Window

/-! The ninth row is an independent final row. No equality between row0
and row8, or between different 76-frame laps, is assumed. -/
namespace N76UniformHeadZeroCut
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem eight_linear_edges_positive_second
    (B C D E K : Nat → Nat)
    (hb : ∀ i, i<9 → BoundedTriple (B i) (C i) (D i))
    (he : ∀ i, i<8 → E i≤18)
    (hk : ∀ i, i<8 → K i≤1)
    (h : ∀ i, i<8 → LinearRow i
      (B i) (C i) (D i) (E i) (K i) (B (i+1)) (C (i+1)) (D (i+1))) :
    0<B 8 := by
  by_cases hz : B 8=0
  · have h8 : Domain 8 (B 8) (C 8) (D 8) := hz
    have h7 := predecessor_227 _ _ _ _ _ _ _ _
      (hb 7 (by decide)) (hb 8 (by decide)) (he 7 (by decide)) (hk 7 (by decide))
      (h 7 (by decide)) h8
    have h6 := predecessor_226 _ _ _ _ _ _ _ _
      (hb 6 (by decide)) (hb 7 (by decide)) (he 6 (by decide)) (hk 6 (by decide))
      (h 6 (by decide)) h7
    have h5 := predecessor_225 _ _ _ _ _ _ _ _
      (hb 5 (by decide)) (hb 6 (by decide)) (he 5 (by decide)) (hk 5 (by decide))
      (h 5 (by decide)) h6
    have h4 := predecessor_224 _ _ _ _ _ _ _ _
      (hb 4 (by decide)) (hb 5 (by decide)) (he 4 (by decide)) (hk 4 (by decide))
      (h 4 (by decide)) h5
    have h3 := predecessor_223 _ _ _ _ _ _ _ _
      (hb 3 (by decide)) (hb 4 (by decide)) (he 3 (by decide)) (hk 3 (by decide))
      (h 3 (by decide)) h4
    have h2 := predecessor_222 _ _ _ _ _ _ _ _
      (hb 2 (by decide)) (hb 3 (by decide)) (he 2 (by decide)) (hk 2 (by decide))
      (h 2 (by decide)) h3
    have h1 := predecessor_221 _ _ _ _ _ _ _ _
      (hb 1 (by decide)) (hb 2 (by decide)) (he 1 (by decide)) (hk 1 (by decide))
      (h 1 (by decide)) h2
    exact False.elim (predecessor_220 _ _ _ _ _ _ _ _
      (hb 0 (by decide)) (hb 1 (by decide)) (he 0 (by decide)) (hk 0 (by decide))
      (h 0 (by decide)) h1)
  · omega

/-- Eight literal four-cell windows, with all source second coefficients
free and heads equal to the listed uniform bulk values, cannot end in
two zero coefficients. No physical-cap converse is asserted. -/
theorem eight_literal_edges_positive_second
    (B C D E K : Nat → Nat)
    (hb : ∀ i, i<9 → BoundedTriple (B i) (C i) (D i))
    (he : ∀ i, i<8 → E i≤18)
    (hk : ∀ i, i<8 → K i≤1)
    (h : ∀ i, i<8 → N76FixedTraceK4Cut.Step (parameters i (B i) (B (i+1)))
      (C i) (D i) (E i) (K i) (C (i+1)) (D (i+1))) :
    0<B 8 := by
  apply eight_linear_edges_positive_second B C D E K hb he hk
  intro i hi
  exact literal_step_implies_linear i _ _ _ _ _ _ _ _ hi
    (hb i (by omega)) (he i hi) (hk i hi) (h i hi)

#print axioms eight_linear_edges_positive_second
#print axioms eight_literal_edges_positive_second
end N76UniformHeadZeroCut
