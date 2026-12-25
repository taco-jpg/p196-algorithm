import P196.UniformSixRelaxationProbe.SeventeenTenRowGapProductCycle
import P196.UniformSixRelaxationProbe.EvenEightEightSeventeenTurn

/-!
The accepted Query14 literal has an exact forbidden W/low segment at
offset6. This excludes its phase-zero normalized observation window
under the actual finite field laws and the explicit origin margin.
The accepted abstract cycle certificate is reused unchanged.
No graph enumeration, hidden periodicity, Entry, or original196 claim.
-/
namespace UniformSixRelaxationProbe.SeventeenTenRowGapPhysicalExclusion

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
open SeventeenTenRowGapProductCycle (cycle recordedInlet)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A same-column embedding of the original18 literal is impossible.
Only offsets6 through15 enter the physical obstruction. -/
theorem fields_no_literal18_window {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+15≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t+6≤u → u≤t+15 → origin u+5≤c)
    (hv : ∀ j : Fin 18,
      normalizeCoefficient rotation (Fields.column E (t+j.val) (c-1))=
        (cycle j.val).w)
    (hl : ∀ j : Fin 18,
      normalizeInlet rotation (Fields.inlet E (t+j.val) (c-1))=
        recordedInlet j.val) : False := by
  exact EvenEightEightSeventeenTurn.fields_normalized_no_even_eight_eight_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven
    E h rotation (t+6) c (by omega) hc (by omega)
    (by simpa only [Nat.add_assoc] using ho)
    (by simpa only [Nat.add_assoc] using hv ⟨6,by decide⟩)
    (by simpa only [Nat.add_assoc] using hv ⟨7,by decide⟩)
    (by simpa only [Nat.add_assoc] using hv ⟨8,by decide⟩)
    (by simpa only [Nat.add_assoc] using hv ⟨9,by decide⟩)
    (by simpa only [Nat.add_assoc] using hv ⟨10,by decide⟩)
    (by simpa only [Nat.add_assoc] using hv ⟨11,by decide⟩)
    (by simpa only [Nat.add_assoc] using hv ⟨12,by decide⟩)
    (by simpa only [Nat.add_assoc] using hv ⟨13,by decide⟩)
    (by simpa only [Nat.add_assoc] using hv ⟨14,by decide⟩)
    (by simpa only [Nat.add_assoc] using hv ⟨15,by decide⟩)
    (by simpa only [Nat.add_assoc] using hl ⟨6,by decide⟩)
    (by simpa only [Nat.add_assoc] using hl ⟨7,by decide⟩)
    (by simpa only [Nat.add_assoc] using hl ⟨8,by decide⟩)
    (by simpa only [Nat.add_assoc] using hl ⟨9,by decide⟩)
    (by simpa only [Nat.add_assoc] using hl ⟨10,by decide⟩)
    (by simpa only [Nat.add_assoc] using hl ⟨11,by decide⟩)
    (by simpa only [Nat.add_assoc] using hl ⟨12,by decide⟩)
    (by simpa only [Nat.add_assoc] using hl ⟨13,by decide⟩)
    (by simpa only [Nat.add_assoc] using hl ⟨14,by decide⟩)

/-- Genuine First228 specialization of the exact original literal exclusion. -/
theorem first228_no_literal18_window
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t+6≤u → u≤t+15 → origin u+5≤c)
    (hv : ∀ j : Fin 18,
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+j.val) (c-1))=
        (cycle j.val).w)
    (hl : ∀ j : Fin 18,
      normalizeInlet rotation (Fields.inlet (edge228 Q) (t+j.val) (c-1))=
        recordedInlet j.val) : False := by
  exact fields_no_literal18_window (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+15))
    rotation t c (Nat.le_refl _) hc heven ho hv hl

#print axioms fields_no_literal18_window
#print axioms first228_no_literal18_window
end UniformSixRelaxationProbe.SeventeenTenRowGapPhysicalExclusion
