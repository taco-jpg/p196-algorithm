import P196.Boundaries.Seam76.CycleLift.Acceptance
import P196.Boundaries.Seam76.CycleLift.VariableWindow

/-! The exact N76 phase lift without a prescribed seam width. Both source
normalizations have the same length automatically; cancellation uses the
fixed prefix and suffix lengths and assumes no target-seam length. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

theorem localEdge_iff_window_variable (t : Nat) (ht : t < 456) (Q Z : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    mwedgeOK 10 (localEdge t Q Z) = true ↔ windowCondition t Q Z := by
  have hJ := junction_bounded t ht Q hQ
  have hg := border_geometry t ht
  rw [localEdge_iff_junction t Q Z hJ, nextJ_border_factorization t Q hJ]
  exact border_splice_iff_variable t (seamLow t Q).2 (seamHigh t Q).2
    (seamLow t Q).1 (seamHigh t Q).1 Z hg.outer_length hg.inner_length
    (by rw [seamLow_length, seamHigh_length])
    hg.before_le_target hg.seamMove_le_one hg.length_balance

theorem localEdge_shift76_variable (t : Nat) (ht : t < 380) (Q Z : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    mwedgeOK 10 (localEdge (t + 76) Q Z) = true ↔
      mwedgeOK 10 (localEdge t Q Z) = true := by
  rw [localEdge_iff_window_variable (t + 76) (by omega) Q Z hQ,
    localEdge_iff_window_variable t (by omega) Q Z hQ]
  have hlo := seamLow_exit_le t Q hQ
  have hhi := seamHigh_exit_le t Q hQ
  simp only [windowCondition, seamLow_shift76, seamHigh_shift76,
    middleOut, targetMiddle,
    lowHead_shift76 t (seamLow t Q).2 ht hlo,
    highLeft_shift76 t (seamHigh t Q).2 ht hhi,
    highRight_shift76 t (seamLow t Q).2 ht hlo,
    targetLeft_shift76 t ht, targetRight_shift76 t ht,
    prefixMatches_shift76 t (seamHigh t Q).2 ht hhi,
    suffixMatches_shift76 t (seamLow t Q).2 ht hlo]

theorem edge_shift76_variable (Q : Nat → List Nat) (t : Nat) (ht : t < 380)
    (hQ : ∀ v ∈ Q (t % 76), v ≤ 18) :
    mwedgeOK 10 (edge Q (t + 76)) = true ↔
      mwedgeOK 10 (edge Q t) = true := by
  have h0 : (t + 76) % 76 = t % 76 := by omega
  have h1 : (t + 76 + 1) % 76 = (t + 1) % 76 := by omega
  simpa only [edge, localEdge, h0, h1] using
    localEdge_shift76_variable t ht (Q (t % 76)) (Q ((t + 1) % 76)) hQ

#print axioms localEdge_iff_window_variable
#print axioms localEdge_shift76_variable
#print axioms edge_shift76_variable

end N76CycleLift
