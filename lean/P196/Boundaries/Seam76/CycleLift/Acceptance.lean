import P196.Boundaries.Seam76.CycleLift.Junction
import P196.Boundaries.Seam76.CycleLift.Window
import P196.Boundaries.Seam76.CycleLift.BorderFacts

/-! Exact acceptance equivalence between consecutive 76-phase copies of the
original N76 moving-wall edge, including its unequal moving trim counts. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

def windowCondition (t : Nat) (Q Z : List Nat) : Prop :=
  prefixMatches t (seamHigh t Q).2 ∧
    middleOut t (seamLow t Q).2 (seamHigh t Q).2
      (seamLow t Q).1 (seamHigh t Q).1 = targetMiddle t Z ∧
    suffixMatches t (seamLow t Q).2

theorem junction_bounded (t : Nat) (ht : t < 456) (Q : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    ∀ v ∈ junction (pieces t) Q, v ≤ 18 := by
  have hg := border_geometry t ht
  intro v hv
  simp only [junction, List.mem_append] at hv
  rcases hv with (hv | hv) | hv
  · exact hg.left_bounded v hv
  · exact hQ v hv
  · exact hg.right_bounded v hv

theorem localEdge_iff_window (t : Nat) (ht : t < 456) (Q Z : List Nat)
    (hQwidth : Q.length = 18) (hZwidth : Z.length = 18)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    mwedgeOK 10 (localEdge t Q Z) = true ↔ windowCondition t Q Z := by
  have hJ := junction_bounded t ht Q hQ
  have hg := border_geometry t ht
  rw [localEdge_iff_junction t Q Z hJ, nextJ_border_factorization t Q hJ]
  exact border_splice_iff t (seamLow t Q).2 (seamHigh t Q).2
    (seamLow t Q).1 (seamHigh t Q).1 Z hg.outer_length hg.inner_length
    ((seamLow_length t Q).trans hQwidth) ((seamHigh_length t Q).trans hQwidth)
    hZwidth hg.before_le_target hg.seamMove_le_one hg.length_balance

/-- This is equality of the complete original checker truth values. The
seam digits are unchanged, while padding rotations and trims are handled by
the exact border equations and the actual carry ports. -/
theorem localEdge_shift76 (t : Nat) (ht : t < 380) (Q Z : List Nat)
    (hQwidth : Q.length = 18) (hZwidth : Z.length = 18)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    mwedgeOK 10 (localEdge (t + 76) Q Z) = true ↔
      mwedgeOK 10 (localEdge t Q Z) = true := by
  rw [localEdge_iff_window (t + 76) (by omega) Q Z hQwidth hZwidth hQ,
    localEdge_iff_window t (by omega) Q Z hQwidth hZwidth hQ]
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

theorem edge_shift76 (Q : Nat → List Nat) (t : Nat) (ht : t < 380)
    (hQwidth : (Q (t % 76)).length = 18)
    (hZwidth : (Q ((t + 1) % 76)).length = 18)
    (hQ : ∀ v ∈ Q (t % 76), v ≤ 18) :
    mwedgeOK 10 (edge Q (t + 76)) = true ↔
      mwedgeOK 10 (edge Q t) = true := by
  have h0 : (t + 76) % 76 = t % 76 := by omega
  have h1 : (t + 76 + 1) % 76 = (t + 1) % 76 := by omega
  simpa only [edge, localEdge, h0, h1] using
    localEdge_shift76 t ht (Q (t % 76)) (Q ((t + 1) % 76)) hQwidth hZwidth hQ

#print axioms junction_bounded
#print axioms localEdge_iff_window
#print axioms localEdge_shift76
#print axioms edge_shift76

end N76CycleLift
