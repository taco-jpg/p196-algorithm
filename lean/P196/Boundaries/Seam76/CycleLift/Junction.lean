import P196.Boundaries.Seam76.CycleLift.Normalization

/-! Reduction of the original N76 checker to its full raw junction equality.
The original unequal moving trim counts are preserved. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

def localEdge (t : Nat) (Q Z : List Nat) : MWEdge :=
  makeEdge (pieces t) (pieces (t + 1)) Q Z (trims t)

/-- Background acceptance is reused without replacing the original moving
left/right junction trims by the stationary V3 convenience edge. -/
theorem localEdge_iff_junction (t : Nat) (Q Z : List Nat)
    (hJ : ∀ v ∈ junction (pieces t) Q, v ≤ 18) :
    mwedgeOK 10 (localEdge t Q Z) = true ↔
      mwNextJ 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
        (pieces t).V (pieces t).C = targetBefore t ++ (Z ++ targetAfter t) := by
  constructor
  · intro h
    simpa only [localEdge, makeEdge, targetBefore, targetAfter, junction,
      List.append_assoc] using (mwedgeOK_sound h).2.2.2.2.2.1
  · intro hj
    have hj' : mwNextJ 10 (pieces t).B (pieces t).U (junction (pieces t) Q)
        (pieces t).V (pieces t).C =
      rp (pieces (t + 1)).U (trims t).pJL ++
        (junction (pieces (t + 1)) Z ++ rp (pieces (t + 1)).V (trims t).pJR) := by
      simpa only [targetBefore, targetAfter, junction, List.append_assoc] using hj
    have hyp := actual_background t Q hJ
    obtain ⟨hg, hnp, hu, hv, hb, hc⟩ :=
      V3JunctionClosure.nonjunction_checks t (junction (pieces t) Q) hJ
    simp only [mwedgeOK, localEdge, makeEdge, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    repeat' apply And.intro
    all_goals first | assumption | exact hyp.base | exact hyp.boundB | exact hyp.boundU |
      exact hyp.boundJ | exact hyp.boundV | exact hyp.boundC | exact hyp.neB |
      exact hyp.extB | exact hyp.neU | exact hyp.neV

#print axioms localEdge_iff_junction

end N76CycleLift
