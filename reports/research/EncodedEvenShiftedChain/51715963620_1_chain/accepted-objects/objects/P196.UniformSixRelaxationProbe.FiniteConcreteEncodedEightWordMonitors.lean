import P196.UniformSixRelaxationProbe.FiniteEncodedEightWordMonitors
import P196.UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor

/-! Concrete fourteen-state monitoring of the existing actual-row code.

Every natural core code decodes to bounded phase, coefficient, and inlet
readouts. This total observation map uses the existing mixed-radix decoder.
Its packed transition and rejection predicates are exactly the reviewed
fourteen-state implementation, with no independent port or decoder premise.

For a finite actual stream, ONE equality with encodedRow supplies the
physical readouts. The physical no-word theorem and the concrete local
identities then imply admissibility of every consumed monitor step.
No table entry, product closure, inherited-monitor identity, or physical
realization converse is asserted. -/
namespace UniformSixRelaxationProbe.FiniteConcreteEncodedEightWordMonitors

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteEncodedEightWordMonitors
open FiniteFourteenStateEightWordMonitor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

universe u

/-- Decoder bounds hold for every natural code, including codes that are not
vertices of a retained graph. ValidNode is not needed for this statement. -/
private theorem read_bounds (code : Nat) (d : Fin 3) :
    readColumn code d<19 ∧ readLow code d<2 := by
  let v := StationaryGraphCertificate.vertexOf code
  have hb : StationaryGraphCertificate.Bounded v :=
    StationaryGraphCertificate.vertexOf_bounded code
  rcases hb with ⟨hw,hz,hx,hb⟩
  have hlz : StationaryTripleProjection.lowZ v≤1 := by
    dsimp only [StationaryTripleProjection.lowZ]
    omega
  have hlx : StationaryTripleProjection.lowX v≤1 := by
    dsimp only [StationaryTripleProjection.lowX]
    omega
  have hd : d.val=0 ∨ d.val=1 ∨ d.val=2 := by
    have h := d.isLt
    omega
  rcases hd with hd | hd | hd
  · simpa only [readColumn,readLow,hd] using
      (show v.w<19 ∧ v.b<2 from ⟨by omega,by omega⟩)
  · simpa only [readColumn,readLow,hd] using
      (show v.z<19 ∧ StationaryTripleProjection.lowZ v<2 from
        ⟨by omega,by omega⟩)
  · simpa only [readColumn,readLow,hd] using
      (show v.x<19 ∧ StationaryTripleProjection.lowX v<2 from
        ⟨by omega,by omega⟩)

/-- Total bounded observation of the existing core code. -/
def codeObservation (code : Nat) : Observation :=
  { phase := StationaryGraphCertificate.phaseOf code
    value := fun d => ⟨readColumn code d,(read_bounds code d).1⟩
    low := fun d => ⟨readLow code d,(read_bounds code d).2⟩ }

theorem code_observation_readouts (code : Nat) :
    (codeObservation code).phase.val=readPhase code ∧
      ∀ d : Fin 3,
        ((codeObservation code).value d).val=readColumn code d ∧
        ((codeObservation code).low d).val=readLow code d :=
  ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩

/-- The exact physical family predicate after decoding one core code. -/
theorem code_family_predicate {α : Type u} (code : α → Nat)
    (i : Fin 6) (j : Nat) (x : α) :
    familyPredicate i j (codeObservation (code x))=
      codeToken (familyVariant i) (familyColumn i) code j x := by
  rfl

def codeDelta {α : Type u} (code : α → Nat)
    (q : PackedState) (x : α) : PackedState :=
  packedDelta q (codeObservation (code x))

def codeMonitorOK {α : Type u} (code : α → Nat)
    (q : PackedState) (x : α) : Prop :=
  packedMonitorOK q (codeObservation (code x))

/-- Concrete local step identity; every overlapping prefix remains encoded. -/
theorem code_decode_step {α : Type u} (code : α → Nat)
    (q : PackedState) (x : α) (i : Fin 6) :
    packedDecode (codeDelta code q x) i=
      FinitePrefixMonitor.step 8
        (codeToken (familyVariant i) (familyColumn i) code)
        (packedDecode q i) x := by
  simpa only [codeDelta,FinitePrefixMonitor.step,code_family_predicate] using
    packed_decode_step q (codeObservation (code x)) i

/-- Rejection is separate from the total concrete next-state map. -/
theorem code_monitorOK_iff {α : Type u} (code : α → Nat)
    (q : PackedState) (x : α) :
    codeMonitorOK code q x ↔ ∀ i : Fin 6,
      ¬FinitePrefixMonitor.hit 8
        (codeToken (familyVariant i) (familyColumn i) code)
        (packedDecode q i) x := by
  simpa only [codeMonitorOK,FinitePrefixMonitor.hit,code_family_predicate] using
    packed_monitorOK_iff q (codeObservation (code x))

/-- ONE exact actual-row code binding implies finite admissibility for the
concrete packed family. No port, seed, decoder-step, or rejection identities
are hypotheses of this endpoint: they are supplied by the imported proofs. -/
theorem fields_code_packed_monitorOK {α : Type u} {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=FinitePhysicalGraph.encodedRow E (s+j) K) :
    ∀ t, t<n →
      codeMonitorOK code
        (FinitePrefixMonitor.encodedScan (codeDelta code) packedReset a t)
        (a t) := by
  exact FiniteEncodedEightWordMonitors.fields_code_family_monitorOK
    E h s K n ht hK ho a code hcode
    familyVariant familyColumn (codeDelta code) packedReset
    packedDecode (codeMonitorOK code)
    packed_decode_reset (code_decode_step code) (code_monitorOK_iff code)

/-- The same exact composition for the genuine finite First228 stream. -/
theorem first228_code_packed_monitorOK {α : Type u}
    (Q : Nat → List Nat) (hQ : First228 Q) (s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=FinitePhysicalGraph.encodedRow (edge228 Q) (s+j) K) :
    ∀ t, t<n →
      codeMonitorOK code
        (FinitePrefixMonitor.encodedScan (codeDelta code) packedReset a t)
        (a t) := by
  exact fields_code_packed_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n)) s K n
    (Nat.le_refl _) hK ho a code hcode

#print axioms code_observation_readouts
#print axioms code_family_predicate
#print axioms code_decode_step
#print axioms code_monitorOK_iff
#print axioms fields_code_packed_monitorOK
#print axioms first228_code_packed_monitorOK

end UniformSixRelaxationProbe.FiniteConcreteEncodedEightWordMonitors
