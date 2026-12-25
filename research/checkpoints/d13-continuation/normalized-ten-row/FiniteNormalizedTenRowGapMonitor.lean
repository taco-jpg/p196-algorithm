import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts
import P196.UniformSixRelaxationProbe.FinitePhysicalTenRowGapMonitor
import P196.UniformSixRelaxationProbe.FiniteConcreteEncodedEightWordMonitors

/-! The physical ten-row exclusion on a normalized observed-code stream.
Inverse observations reuse the bounded codeObservation map and the exact
readout transport. The added clock offset is even, preserving mask parity.
No complemented physical field, saved-core entry, retained adjacency,
successor closure, or physical realization of a table cycle is asserted. -/
namespace UniformSixRelaxationProbe.FiniteNormalizedTenRowGapMonitor

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteFourteenStateEightWordMonitor (Column Observation)
open FiniteEncodedEightWordMonitors (readPhase readColumn readLow)
open FiniteTenRowGapMonitor (familyPredicate packedMonitorOK packedDelta packedReset)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Bounded inverse observation. Only phase parity is used by the mask. -/
def inverseObservation (rotation code : Nat) : Observation :=
  FiniteConcreteEncodedEightWordMonitors.codeObservation
    (FiniteNormalizedFieldReadouts.normalizeCode rotation (readPhase code) code)

private theorem inverse_readouts (rotation code : Nat) :
    (inverseObservation rotation code).phase.val%2=readPhase code%2 ∧
      ∀ d : Column,
        ((inverseObservation rotation code).value d).val=
          FiniteNormalizedFieldReadouts.denormalizedReadColumn rotation code d ∧
        ((inverseObservation rotation code).low d).val=
          FiniteNormalizedFieldReadouts.denormalizedReadLow rotation code d := by
  have hp := FiniteNormalizedFieldReadouts.normalized_code_ports
    rotation (readPhase code) code
  constructor
  · change readPhase
      (FiniteNormalizedFieldReadouts.normalizeCode rotation (readPhase code) code)%2=
        readPhase code%2
    exact hp.1
  · intro d
    change readColumn
      (FiniteNormalizedFieldReadouts.normalizeCode rotation (readPhase code) code) d=
        FiniteNormalizedFieldReadouts.denormalizedReadColumn rotation code d ∧
      readLow
        (FiniteNormalizedFieldReadouts.normalizeCode rotation (readPhase code) code) d=
          FiniteNormalizedFieldReadouts.denormalizedReadLow rotation code d
    exact hp.2 d

private theorem fields_inverse_observation_ports {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K)
    (code : Nat)
    (hcode : code=FiniteNormalizedFieldReadouts.normalizedEncodedRow E rotation t K) :
    (inverseObservation rotation code).phase.val%2=t%2 ∧
      ∀ d : Column,
        ((inverseObservation rotation code).value d).val=
          Fields.column E t (K+d.val) ∧
        ((inverseObservation rotation code).low d).val=
          Fields.inlet E t (K+d.val) := by
  subst code
  have hp := FiniteNormalizedFieldReadouts.fields_denormalized_ports
    E h rotation t K ht hK ho
  have hi := inverse_readouts rotation
    (FiniteNormalizedFieldReadouts.normalizedEncodedRow E rotation t K)
  exact ⟨hi.1.trans hp.1,fun d =>
    ⟨(hi.2 d).1.trans (hp.2 d).1,(hi.2 d).2.trans (hp.2 d).2⟩⟩

/-- One exact normalized-code binding replaces independent coefficient,
inlet and parity assumptions. Every complete window uses the same field. -/
theorem fields_no_normalized_ten_row_word {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+6≤K)
    (code : Nat → Nat)
    (hcode : ∀ j, j<n →
      code j=FiniteNormalizedFieldReadouts.normalizedEncodedRow E rotation (s+j) K)
    (d : Column) :
    FinitePrefixMonitor.NoWord 10 (familyPredicate d)
      (fun j => inverseObservation rotation (code j)) n := by
  have hp (j : Nat) (hj : j<n) :
      (inverseObservation rotation (code j)).phase.val%2=(s+j)%2 ∧
        ∀ e : Column,
          ((inverseObservation rotation (code j)).value e).val=
            Fields.column E (s+j) (K+e.val) ∧
          ((inverseObservation rotation (code j)).low e).val=
            Fields.inlet E (s+j) (K+e.val) := by
    have hleft := ho (s+j) (by omega) (by omega)
    exact fields_inverse_observation_ports E h rotation (s+j) K
      (by omega) hK (by omega) (code j) (hcode j hj)
  exact FinitePhysicalTenRowGapMonitor.fields_no_ten_row_word
    E h s K n ht hK ho (fun j => inverseObservation rotation (code j))
    (fun j hj => (hp j hj).1)
    (fun j hj e => ((hp j hj).2 e).1)
    (fun j hj e => ((hp j hj).2 e).2) d

/-- The unchanged concrete ten-row monitor is admissible after inverse
observation transport, for every rotation and finite source horizon. -/
theorem fields_normalized_ten_row_monitorOK {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+6≤K)
    (code : Nat → Nat)
    (hcode : ∀ j, j<n →
      code j=FiniteNormalizedFieldReadouts.normalizedEncodedRow E rotation (s+j) K) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset
          (fun j => inverseObservation rotation (code j)) t)
        (inverseObservation rotation (code t)) := by
  apply FiniteTenRowGapMonitor.packed_scan_noWord_admissible
    (fun j => inverseObservation rotation (code j)) n
  intro d
  exact fields_no_normalized_ten_row_word E h rotation s K n
    ht hK ho code hcode d

theorem first228_normalized_ten_row_monitorOK
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n → origin u+6≤K)
    (code : Nat → Nat)
    (hcode : ∀ j, j<n →
      code j=FiniteNormalizedFieldReadouts.normalizedEncodedRow
        (edge228 Q) rotation (s+j) K) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset
          (fun j => inverseObservation rotation (code j)) t)
        (inverseObservation rotation (code t)) := by
  exact fields_normalized_ten_row_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n)) rotation s K n
    (Nat.le_refl _) hK ho code hcode

#print axioms fields_no_normalized_ten_row_word
#print axioms fields_normalized_ten_row_monitorOK
#print axioms first228_normalized_ten_row_monitorOK

end UniformSixRelaxationProbe.FiniteNormalizedTenRowGapMonitor
