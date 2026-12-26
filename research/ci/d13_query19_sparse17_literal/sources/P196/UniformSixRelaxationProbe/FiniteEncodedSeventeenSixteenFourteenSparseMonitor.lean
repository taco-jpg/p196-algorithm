import P196.UniformSixRelaxationProbe.FinitePhysicalSeventeenSixteenFourteenSparseMonitor
import P196.UniformSixRelaxationProbe.FiniteConcreteEncodedEightWordMonitors

/-! Exact code-level sparse eight-token monitoring. Only low offsets2/6
are tested. The accepted total codeObservation and actual-row readout theorems
supply every port from the SAME field history and one fixed rotation.
Physical admission retains four future rows beyond the observed token prefix,
with the full original origin+7 scalar margin; terminal inlets stay free.
Arbitrary saved-state seams are retained. No global complemented Fields
stream, retained membership or physical converse is assumed. -/
namespace UniformSixRelaxationProbe.FiniteEncodedSeventeenSixteenFourteenSparseMonitor
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteFourteenStateEightWordMonitor (Column PackedState)
open FiniteConcreteEncodedEightWordMonitors (codeObservation)
open FiniteEncodedEightWordMonitors (readColumn readLow readPhase)
open FiniteNormalizedFieldReadouts (normalizedEncodedRow)
open FiniteSeventeenSixteenFourteenSparseMonitor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
universe u

def codePredicate {α : Type u} (d : Column) (code : α → Nat)
    (j : Nat) (x : α) : Prop :=
  readColumn (code x) d=wordValue j ∧
    (j=0 → readPhase (code x)%2=0) ∧
    (j=2 ∨ j=6 → readLow (code x) d=0)

theorem code_family_predicate {α : Type u} (code : α → Nat)
    (d : Column) (j : Nat) (x : α) :
    familyPredicate d j (codeObservation (code x))=
      codePredicate d code j x := by
  rfl

def codeDelta {α : Type u} (code : α → Nat)
    (q : PackedState) (x : α) : PackedState :=
  packedDelta q (codeObservation (code x))

def codeMonitorOK {α : Type u} (code : α → Nat)
    (q : PackedState) (x : α) : Prop :=
  packedMonitorOK q (codeObservation (code x))

theorem code_decode_step {α : Type u} (code : α → Nat)
    (q : PackedState) (x : α) (d : Column) :
    packedDecode (codeDelta code q x) d=
      FinitePrefixMonitor.step 8 (codePredicate d code)
        (packedDecode q d) x := by
  simpa only [codeDelta,FinitePrefixMonitor.step,code_family_predicate] using
    packed_decode_step q (codeObservation (code x)) d

theorem code_monitorOK_iff {α : Type u} (code : α → Nat)
    (q : PackedState) (x : α) :
    codeMonitorOK code q x ↔ ∀ d : Column,
      ¬FinitePrefixMonitor.hit 8 (codePredicate d code)
        (packedDecode q d) x := by
  simpa only [codeMonitorOK,FinitePrefixMonitor.hit,code_family_predicate] using
    packed_monitorOK_iff q (codeObservation (code x))

/-- A saved path retains its actual initial state, including the seam. -/
theorem code_path_excludes_word {α : Type u} (a : Nat → α)
    (code : α → Nat) (states : Nat → PackedState)
    (hstep : ∀ t, states (t+1)=codeDelta code (states t) (a t))
    (hallow : ∀ t, codeMonitorOK code (states t) (a t))
    (d : Column) (s : Nat) :
    ¬FinitePrefixMonitor.Matches 8 (codePredicate d code) a s := by
  intro hm
  apply packed_path_excludes_word
    (fun t => codeObservation (code (a t))) states hstep hallow d s
  intro j hj
  exact hm j hj

private theorem code_scan_admissible {α : Type u} (a : Nat → α)
    (code : α → Nat) (n : Nat)
    (hNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 8 (codePredicate d code) a n) :
    ∀ t, t<n →
      codeMonitorOK code
        (FinitePrefixMonitor.encodedScan (codeDelta code) packedReset a t)
        (a t) := by
  exact FinitePrefixMonitor.encoded_family_monitorOK
    (fun _ : Column => 8) (fun d => codePredicate d code)
    (codeDelta code) packedReset packedDecode (codeMonitorOK code) a n
    (fun _ => (by decide : 2≤(8 : Nat)))
    packed_decode_reset (code_decode_step code) (code_monitorOK_iff code) hNo

theorem fields_code_packed_monitorOK {α : Type u} {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n+3≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=FinitePhysicalGraph.encodedRow E (s+j) K) :
    ∀ t, t<n →
      codeMonitorOK code
        (FinitePrefixMonitor.encodedScan (codeDelta code) packedReset a t)
        (a t) := by
  have ports (j : Nat) (hj : j<n) :
      readPhase (code (a j))%2=(s+j)%2 ∧ ∀ d : Column,
        readColumn (code (a j)) d=Fields.column E (s+j) (K+d.val) ∧
        readLow (code (a j)) d=Fields.inlet E (s+j) (K+d.val) := by
    rw [hcode j hj]
    have hou := ho (s+j) (by omega) (by omega)
    exact FiniteEncodedEightWordMonitors.fields_encoded_ports
      E h (s+j) K (by omega) hK (by omega)
  apply code_scan_admissible a code n
  intro d
  exact FinitePhysicalSeventeenSixteenFourteenSparseMonitor.fields_no_sparse_word
    E h s K n ht hK ho (fun j => codeObservation (code (a j)))
    (fun j hj => (ports j hj).1)
    (fun j hj d => ((ports j hj).2 d).1)
    (fun j hj d => ((ports j hj).2 d).2) d

theorem first228_code_packed_monitorOK {α : Type u}
    (Q : Nat → List Nat) (hQ : First228 Q) (s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=FinitePhysicalGraph.encodedRow (edge228 Q) (s+j) K) :
    ∀ t, t<n →
      codeMonitorOK code
        (FinitePrefixMonitor.encodedScan (codeDelta code) packedReset a t)
        (a t) := by
  exact fields_code_packed_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n+3)) s K n
    (Nat.le_refl _) hK ho a code hcode

/-- Raw normalized code at one fixed rotation; actual low correlations stay. -/
theorem fields_normalized_code_packed_monitorOK {α : Type u} {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation s K n : Nat)
    (ht : s+n+3≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=normalizedEncodedRow E rotation (s+j) K) :
    ∀ t, t<n →
      codeMonitorOK code
        (FinitePrefixMonitor.encodedScan (codeDelta code) packedReset a t)
        (a t) := by
  have ports (j : Nat) (hj : j<n) :
      readPhase (code (a j))%2=(s+j)%2 ∧ ∀ d : Column,
        readColumn (code (a j)) d=
          FiniteNormalizedFieldReadouts.normalizeCoefficient rotation
            (Fields.column E (s+j) (K+d.val)) ∧
        readLow (code (a j)) d=
          FiniteNormalizedFieldReadouts.normalizeInlet rotation
            (Fields.inlet E (s+j) (K+d.val)) := by
    rw [hcode j hj]
    have hou := ho (s+j) (by omega) (by omega)
    exact FiniteNormalizedFieldReadouts.fields_normalized_ports
      E h rotation (s+j) K (by omega) hK (by omega)
  apply code_scan_admissible a code n
  intro d
  exact FinitePhysicalSeventeenSixteenFourteenSparseMonitor.fields_no_normalized_sparse_word
    E h rotation s K n ht hK ho (fun j => codeObservation (code (a j)))
    (fun j hj => (ports j hj).1)
    (fun j hj d => ((ports j hj).2 d).1)
    (fun j hj d => ((ports j hj).2 d).2) d

theorem first228_normalized_code_packed_monitorOK {α : Type u}
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n+4 → origin u+6≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=normalizedEncodedRow (edge228 Q) rotation (s+j) K) :
    ∀ t, t<n →
      codeMonitorOK code
        (FinitePrefixMonitor.encodedScan (codeDelta code) packedReset a t)
        (a t) := by
  exact fields_normalized_code_packed_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n+3)) rotation s K n
    (Nat.le_refl _) hK ho a code hcode

#print axioms code_family_predicate
#print axioms code_decode_step
#print axioms code_monitorOK_iff
#print axioms code_path_excludes_word
#print axioms fields_code_packed_monitorOK
#print axioms first228_code_packed_monitorOK
#print axioms fields_normalized_code_packed_monitorOK
#print axioms first228_normalized_code_packed_monitorOK

end UniformSixRelaxationProbe.FiniteEncodedSeventeenSixteenFourteenSparseMonitor
