import P196.UniformSixRelaxationProbe.FinitePhysicalEightWordMonitors
import P196.UniformSixRelaxationProbe.FinitePhysicalGraph

/-! Exact observable readouts from the existing mixed-radix actual-row code.

The already accepted phase/vertex decoding theorems are applied directly to
the bounded actual source row. Three existing inlet-step laws identify the
visible low ports. No uniform-right, target-row, ValidNode, graph-membership,
or period hypothesis is needed for this decoding statement.

A single exact core-code binding on one finite physical stream then supplies
all three premises of the physical eight-word monitor bridge. Concrete code
membership, packed-monitor identities, table entry, and closure remain open. -/

namespace UniformSixRelaxationProbe.FiniteEncodedEightWordMonitors

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FinitePhysicalTripleProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

universe u

def readPhase (code : Nat) : Nat :=
  (StationaryGraphCertificate.phaseOf code).val

def readColumn (code : Nat) (d : Fin 3) : Nat :=
  let v := StationaryGraphCertificate.vertexOf code
  match d.val with
  | 0 => v.w
  | 1 => v.z
  | _ => v.x

def readLow (code : Nat) (d : Fin 3) : Nat :=
  let v := StationaryGraphCertificate.vertexOf code
  match d.val with
  | 0 => v.b
  | 1 => StationaryTripleProjection.lowZ v
  | _ => StationaryTripleProjection.lowX v

def codeToken {α : Type u} (variant : Bool) (d : Fin 3)
    (code : α → Nat) : Nat → α → Prop :=
  FinitePhysicalEightWordMonitors.token variant d
    (fun x => readPhase (code x))
    (fun x => readColumn (code x)) (fun x => readLow (code x))

/-- Decode the actual phase, three coefficients, and three actual low ports.
This is a source-row identity, without a claim of symbolic ValidNode. -/
theorem fields_encoded_ports {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K) :
    readPhase (FinitePhysicalGraph.encodedRow E t K)%2=t%2 ∧
      ∀ d : Fin 3,
        readColumn (FinitePhysicalGraph.encodedRow E t K) d=
          Fields.column E t (K+d.val) ∧
        readLow (FinitePhysicalGraph.encodedRow E t K) d=
          Fields.inlet E t (K+d.val) := by
  let v := StationaryTripleProjection.project (actualRow E t K)
  have hvbound := Physical.column_bound E h t (K-1) ht
  have hibound := Physical.inlet_bound E h t (K-1) ht
  have hb : StationaryGraphCertificate.Bounded v := by
    change Fields.column E t K≤18 ∧
      Fields.column E t (K+1)≤18 ∧
      Fields.column E t (K+2)≤18 ∧
      (Fields.column E t (K-1)+Fields.inlet E t (K-1))/10≤1
    exact ⟨Physical.column_bound E h t K ht,
      Physical.column_bound E h t (K+1) ht,
      Physical.column_bound E h t (K+2) ht,by omega⟩
  have hp : StationaryGraphCertificate.phaseOf
      (FinitePhysicalGraph.encodedRow E t K)=phase6 t :=
    StationaryGraphCertificate.phaseOf_encode (phase6 t) v hb
  have hv : StationaryGraphCertificate.vertexOf
      (FinitePhysicalGraph.encodedRow E t K)=v :=
    StationaryGraphCertificate.vertexOf_encode (phase6 t) v hb
  have hk : K-1+1=K := by omega
  have low0 : Fields.inlet E t K=v.b := by
    have hs := Physical.inlet_step E h t (K-1) ht (by omega) (by omega)
    simpa only [hk] using hs
  have low1 : Fields.inlet E t (K+1)=StationaryTripleProjection.lowZ v := by
    have hs := Physical.inlet_step E h t K ht (by omega) (by omega)
    rw [low0] at hs
    exact hs
  have low2 : Fields.inlet E t (K+2)=StationaryTripleProjection.lowX v := by
    have hs := Physical.inlet_step E h t (K+1) ht (by omega) (by omega)
    rw [low1] at hs
    exact hs
  constructor
  · change (StationaryGraphCertificate.phaseOf
        (FinitePhysicalGraph.encodedRow E t K)).val%2=t%2
    rw [hp]
    change (t%6)%2=t%2
    exact Nat.mod_mod_of_dvd t (by decide : 2∣6)
  · intro d
    have hd : d.val=0 ∨ d.val=1 ∨ d.val=2 := by
      have hdlt := d.isLt
      omega
    rcases hd with hd | hd | hd
    · constructor
      · simpa only [readColumn,hd,hv,Nat.add_zero] using
          (rfl : v.w=Fields.column E t K)
      · simpa only [readLow,hd,hv,Nat.add_zero] using low0.symm
    · constructor
      · simpa only [readColumn,hd,hv] using
          (rfl : v.z=Fields.column E t (K+1))
      · simpa only [readLow,hd,hv] using low1.symm
    · constructor
      · simpa only [readColumn,hd,hv] using
          (rfl : v.x=Fields.column E t (K+2))
      · simpa only [readLow,hd,hv] using low2.symm

private theorem fields_code_ports {α : Type u} {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=FinitePhysicalGraph.encodedRow E (s+j) K)
    (j : Nat) (hj : j<n) :
    readPhase (code (a j))%2=(s+j)%2 ∧ ∀ d : Fin 3,
      readColumn (code (a j)) d=Fields.column E (s+j) (K+d.val) ∧
      readLow (code (a j)) d=Fields.inlet E (s+j) (K+d.val) := by
  rw [hcode j hj]
  have hoj := ho (s+j) (by omega) (by omega)
  exact fields_encoded_ports E h (s+j) K (by omega) hK (by omega)

/-- The exact encoded-row binding alone supplies every observable predicate
needed by the corresponding physical forbidden-window theorem. -/
theorem fields_code_no_eight_word {α : Type u} {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=FinitePhysicalGraph.encodedRow E (s+j) K)
    (variant : Bool) (d : Fin 3) :
    FinitePrefixMonitor.NoWord 8 (codeToken variant d code) a n := by
  have ports := fields_code_ports E h s K n ht hK ho a code hcode
  exact FinitePhysicalEightWordMonitors.fields_no_eight_word
    E h s K n ht hK ho a (fun x => readPhase (code x))
    (fun x => readColumn (code x)) (fun x => readLow (code x))
    (fun j hj => (ports j hj).1)
    (fun j hj d => ((ports j hj).2 d).1)
    (fun j hj d => ((ports j hj).2 d).2) variant d

/-- One actual-row code binding and the explicit local packed-state
identities imply every finite monitor transition is admissible. -/
theorem fields_code_family_monitorOK {α : Type u} {M T qCount pCount : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=FinitePhysicalGraph.encodedRow E (s+j) K)
    (variant : Fin pCount → Bool) (columnIndex : Fin pCount → Fin 3)
    (delta : Fin qCount → α → Fin qCount) (seed : Fin qCount)
    (decode : Fin qCount → Fin pCount → Nat → Prop)
    (monitorOK : Fin qCount → α → Prop)
    (hseed : ∀ i, decode seed i=FinitePrefixMonitor.empty)
    (hstep : ∀ q x i,
      decode (delta q x) i=FinitePrefixMonitor.step 8
        (codeToken (variant i) (columnIndex i) code) (decode q i) x)
    (hallow : ∀ q x, monitorOK q x ↔ ∀ i,
      ¬FinitePrefixMonitor.hit 8
        (codeToken (variant i) (columnIndex i) code) (decode q i) x) :
    ∀ t, t<n →
      monitorOK (FinitePrefixMonitor.encodedScan delta seed a t) (a t) := by
  have ports := fields_code_ports E h s K n ht hK ho a code hcode
  exact FinitePhysicalEightWordMonitors.fields_family_monitorOK
    E h s K n ht hK ho a (fun x => readPhase (code x))
    (fun x => readColumn (code x)) (fun x => readLow (code x))
    (fun j hj => (ports j hj).1)
    (fun j hj d => ((ports j hj).2 d).1)
    (fun j hj d => ((ports j hj).2 d).2)
    variant columnIndex delta seed decode monitorOK hseed hstep hallow

theorem first228_code_family_monitorOK {α : Type u} {qCount pCount : Nat}
    (Q : Nat → List Nat) (hQ : First228 Q) (s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=FinitePhysicalGraph.encodedRow (edge228 Q) (s+j) K)
    (variant : Fin pCount → Bool) (columnIndex : Fin pCount → Fin 3)
    (delta : Fin qCount → α → Fin qCount) (seed : Fin qCount)
    (decode : Fin qCount → Fin pCount → Nat → Prop)
    (monitorOK : Fin qCount → α → Prop)
    (hseed : ∀ i, decode seed i=FinitePrefixMonitor.empty)
    (hstep : ∀ q x i,
      decode (delta q x) i=FinitePrefixMonitor.step 8
        (codeToken (variant i) (columnIndex i) code) (decode q i) x)
    (hallow : ∀ q x, monitorOK q x ↔ ∀ i,
      ¬FinitePrefixMonitor.hit 8
        (codeToken (variant i) (columnIndex i) code) (decode q i) x) :
    ∀ t, t<n →
      monitorOK (FinitePrefixMonitor.encodedScan delta seed a t) (a t) := by
  exact fields_code_family_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n)) s K n
    (Nat.le_refl _) hK ho a code hcode
    variant columnIndex delta seed decode monitorOK hseed hstep hallow

#print axioms fields_encoded_ports
#print axioms fields_code_no_eight_word
#print axioms fields_code_family_monitorOK
#print axioms first228_code_family_monitorOK

end UniformSixRelaxationProbe.FiniteEncodedEightWordMonitors
