import P196.UniformSixRelaxationProbe.FiniteNormalizedSeventeenTenRowGapMonitor
import P196.UniformSixRelaxationProbe.TenRowGapProductCycle

/-! The accepted Query13 literal contains the newly excluded seventeen word
on its first observed column at offset2. The physical impossibility below
retains every finite normalized-readout margin. It does not assert a
global completeness theorem for the saved graph or an original196 entry. -/
namespace UniformSixRelaxationProbe.TenRowGapLiteralPhysicalObstruction

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteFourteenStateEightWordMonitor (Column)
open FiniteNormalizedFieldReadouts (normalizeCoefficient normalizeInlet)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- This is a new ten-token statement about the already accepted literal,
not another proof of its inherited relaxation certificate. -/
theorem literal_seventeen_word :
    FinitePrefixMonitor.Matches 10
      (FiniteSeventeenTenRowGapMonitor.familyPredicate ⟨0,by decide⟩)
      TenRowGapProductCycle.observation 2 := by
  have finite : ∀ j : Fin 10,
      FiniteSeventeenTenRowGapMonitor.predicate j.val
        (FiniteFourteenStateEightWordMonitor.tokenAt
          (TenRowGapProductCycle.observation (2+j.val)) ⟨0,by decide⟩) := by
    decide +kernel
  intro j hj
  exact finite ⟨j,hj⟩

/-- No single physical field with the stated margins has these twelve
raw normalized observations, for any fixed clock rotation. -/
theorem no_normalized_fields_literal {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation s K : Nat)
    (ht : s+12≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+12 → origin u+6≤K)
    (hphase : ∀ j, j<12 →
      (TenRowGapProductCycle.observation j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<12 → ∀ d : Column,
      ((TenRowGapProductCycle.observation j).value d).val=
        normalizeCoefficient rotation (Fields.column E (s+j) (K+d.val)))
    (hinlet : ∀ j, j<12 → ∀ d : Column,
      ((TenRowGapProductCycle.observation j).low d).val=
        normalizeInlet rotation (Fields.inlet E (s+j) (K+d.val))) : False := by
  have hNo :=
    FiniteNormalizedSeventeenTenRowGapMonitor.fields_no_normalized_ten_row_word
      E h rotation s K 12 ht hK ho TenRowGapProductCycle.observation
      hphase hcolumn hinlet ⟨0,by decide⟩
  exact hNo 2 (by decide) literal_seventeen_word

/-- The same obstruction on the original First228 field, with the same
normalized observation equalities and interior margin. -/
theorem no_normalized_first228_literal
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation s K : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+12 → origin u+6≤K)
    (hphase : ∀ j, j<12 →
      (TenRowGapProductCycle.observation j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<12 → ∀ d : Column,
      ((TenRowGapProductCycle.observation j).value d).val=
        normalizeCoefficient rotation
          (Fields.column (edge228 Q) (s+j) (K+d.val)))
    (hinlet : ∀ j, j<12 → ∀ d : Column,
      ((TenRowGapProductCycle.observation j).low d).val=
        normalizeInlet rotation
          (Fields.inlet (edge228 Q) (s+j) (K+d.val))) : False := by
  exact no_normalized_fields_literal (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+12)) rotation s K
    (Nat.le_refl _) hK ho hphase hcolumn hinlet

#print axioms literal_seventeen_word
#print axioms no_normalized_fields_literal
#print axioms no_normalized_first228_literal

end UniformSixRelaxationProbe.TenRowGapLiteralPhysicalObstruction
