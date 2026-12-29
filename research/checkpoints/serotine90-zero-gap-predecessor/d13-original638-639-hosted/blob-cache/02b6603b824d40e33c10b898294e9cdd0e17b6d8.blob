import P196.UniformSixRelaxationProbe.StationaryClockComplement
import P196.UniformSixRelaxationProbe.FiniteEncodedEightWordMonitors

/-! Exact observable transport for the accepted clock normalization.
Odd rotations complement coefficients and every visible low carry.
The absolute update parity is unchanged. Inverse readouts recover the
original physical observations without constructing a complemented field.
No saved-core membership, entry, edge closure, or return hypothesis is
created or removed by this readout interface. -/
namespace UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle StationaryTripleProjection
open StationaryGraphCertificate StationaryClockComplement
open FiniteEncodedEightWordMonitors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def normalizeCoefficient (rotation q : Nat) : Nat :=
  if rotation%2=0 then q else 18-q

def normalizeInlet (rotation b : Nat) : Nat :=
  if rotation%2=0 then b else 1-b

def normalizeCode (rotation t code : Nat) : Nat :=
  encode (normalizedPhase rotation t)
    (normalizeVertex rotation (vertexOf code))

def normalizedEncodedRow (E : Nat → MWEdge) (rotation t K : Nat) : Nat :=
  normalizeCode rotation t (FinitePhysicalGraph.encodedRow E t K)

def denormalizedReadColumn (rotation code : Nat) (d : Fin 3) : Nat :=
  normalizeCoefficient rotation (readColumn code d)

def denormalizedReadLow (rotation code : Nat) (d : Fin 3) : Nat :=
  normalizeInlet rotation (readLow code d)

private theorem normalized_phase_parity (rotation t : Nat) :
    (normalizedPhase rotation t).val%2=t%2 := by
  have ho : clockOffset rotation%2=0 := by
    by_cases he : rotation%2=0
    · simpa only [clockOffset,if_pos he,Nat.add_zero] using he
    · simp only [clockOffset,if_neg he]
      omega
  change ((t+clockOffset rotation)%6)%2=t%2
  calc
    ((t+clockOffset rotation)%6)%2=(t+clockOffset rotation)%2 :=
      Nat.mod_mod_of_dvd _ (by decide : 2∣6)
    _=t%2 := by rw [Nat.add_mod,ho,Nat.add_zero,Nat.mod_mod]

private theorem normalized_bounded (rotation : Nat) (v : Vertex)
    (hv : Bounded v) : Bounded (normalizeVertex rotation v) := by
  by_cases he : rotation%2=0
  · simpa only [normalizeVertex,if_pos he] using hv
  · unfold Bounded
    simp only [normalizeVertex,if_neg he,complementVertex]
    exact ⟨Nat.sub_le 18 v.w,Nat.sub_le 18 v.z,
      Nat.sub_le 18 v.x,Nat.sub_le 1 v.b⟩

private theorem lowZ_complement (v : Vertex) (hv : Bounded v) :
    lowZ (complementVertex v)=1-lowZ v := by
  simpa [lowZ,complementVertex] using congrArg Prod.snd
    (P196.PaperCarryCentralizer.complement_column
      (b := 10) (p := v.w) (c := v.b) (by decide) hv.1 hv.2.2.2)

private theorem lowX_complement (v : Vertex) (hv : Bounded v) :
    lowX (complementVertex v)=1-lowX v := by
  have hz : lowZ v≤1 := by
    have hw := hv.1
    have hb := hv.2.2.2
    unfold lowZ
    omega
  have hc := congrArg Prod.snd
    (P196.PaperCarryCentralizer.complement_column
      (b := 10) (p := v.z) (c := lowZ v) (by decide) hv.2.1 hz)
  change ((18-v.z)+lowZ (complementVertex v))/10=1-lowX v
  rw [lowZ_complement v hv]
  simpa [lowX] using hc

private theorem coefficient_involution (rotation q : Nat) (hq : q≤18) :
    normalizeCoefficient rotation (normalizeCoefficient rotation q)=q := by
  by_cases he : rotation%2=0
  · simp only [normalizeCoefficient,if_pos he]
  · simp only [normalizeCoefficient,if_neg he]
    omega

private theorem inlet_involution (rotation b : Nat) (hb : b≤1) :
    normalizeInlet rotation (normalizeInlet rotation b)=b := by
  by_cases he : rotation%2=0
  · simp only [normalizeInlet,if_pos he]
  · simp only [normalizeInlet,if_neg he]
    omega

/-- Reuse the accepted decoder and column-complement identities on one
bounded decoded vertex. No validity, edge, or core-membership premise occurs. -/
theorem normalized_code_ports (rotation t code : Nat) :
    readPhase (normalizeCode rotation t code)%2=t%2 ∧
      ∀ d : Fin 3,
        readColumn (normalizeCode rotation t code) d=
          normalizeCoefficient rotation (readColumn code d) ∧
        readLow (normalizeCode rotation t code) d=
          normalizeInlet rotation (readLow code d) := by
  have hb := vertexOf_bounded code
  have hn := normalized_bounded rotation (vertexOf code) hb
  have hp : phaseOf (normalizeCode rotation t code)=
      normalizedPhase rotation t :=
    phaseOf_encode (normalizedPhase rotation t)
      (normalizeVertex rotation (vertexOf code)) hn
  have hv : vertexOf (normalizeCode rotation t code)=
      normalizeVertex rotation (vertexOf code) :=
    vertexOf_encode (normalizedPhase rotation t)
      (normalizeVertex rotation (vertexOf code)) hn
  constructor
  · change (phaseOf (normalizeCode rotation t code)).val%2=t%2
    rw [hp]
    exact normalized_phase_parity rotation t
  · intro d
    by_cases he : rotation%2=0
    · constructor
      · simp only [readColumn,hv,normalizeVertex,if_pos he,normalizeCoefficient]
      · simp only [readLow,hv,normalizeVertex,if_pos he,normalizeInlet]
    · have hd : d.val=0 ∨ d.val=1 ∨ d.val=2 := by
        have hlt := d.isLt
        omega
      rcases hd with hd | hd | hd
      · constructor
        · simp only [readColumn,hv,normalizeVertex,if_neg he,
            complementVertex,normalizeCoefficient,hd]
        · simp only [readLow,hv,normalizeVertex,if_neg he,
            complementVertex,normalizeInlet,hd]
      · constructor
        · simp only [readColumn,hv,normalizeVertex,if_neg he,
            complementVertex,normalizeCoefficient,hd]
        · simpa only [readLow,hv,normalizeVertex,if_neg he,
            normalizeInlet,hd] using lowZ_complement (vertexOf code) hb
      · constructor
        · simp only [readColumn,hv,normalizeVertex,if_neg he,
            complementVertex,normalizeCoefficient,hd]
        · simpa only [readLow,hv,normalizeVertex,if_neg he,
            normalizeInlet,hd] using lowX_complement (vertexOf code) hb

/-- The code is exactly the normalized observed tuple in the accepted
FourVisibleReturn conclusion. This identity creates no core index. -/
theorem fields_normalized_code_eq {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K) :
    normalizedEncodedRow E rotation t K=
      encode (normalizedPhase rotation t)
        (normalizeVertex rotation
          ⟨Fields.column E t K,Fields.column E t (K+1),
           Fields.column E t (K+2),Fields.inlet E t K⟩) := by
  let v := vertexOf (FinitePhysicalGraph.encodedRow E t K)
  have hp := fields_encoded_ports E h t K ht hK ho
  have hw : v.w=Fields.column E t K := by
    simpa only [v,readColumn,Nat.add_zero] using (hp.2 (0 : Fin 3)).1
  have hz : v.z=Fields.column E t (K+1) := by
    simpa only [v,readColumn] using (hp.2 (1 : Fin 3)).1
  have hx : v.x=Fields.column E t (K+2) := by
    simpa only [v,readColumn] using (hp.2 (2 : Fin 3)).1
  have hb : v.b=Fields.inlet E t K := by
    simpa only [v,readLow,Nat.add_zero] using (hp.2 (0 : Fin 3)).2
  have hv : v=⟨Fields.column E t K,Fields.column E t (K+1),
      Fields.column E t (K+2),Fields.inlet E t K⟩ := by
    calc
      v=⟨v.w,v.z,v.x,v.b⟩ := by cases v <;> rfl
      _=⟨Fields.column E t K,Fields.column E t (K+1),
          Fields.column E t (K+2),Fields.inlet E t K⟩ := by rw [hw,hz,hx,hb]
  exact congrArg
    (fun q => encode (normalizedPhase rotation t) (normalizeVertex rotation q)) hv

/-- Normalized low readouts equal the SAME actual inlet for even rotations,
and one minus that inlet for odd rotations, on each of the three columns. -/
theorem fields_normalized_ports {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K) :
    readPhase (normalizedEncodedRow E rotation t K)%2=t%2 ∧
      ∀ d : Fin 3,
        readColumn (normalizedEncodedRow E rotation t K) d=
          normalizeCoefficient rotation (Fields.column E t (K+d.val)) ∧
        readLow (normalizedEncodedRow E rotation t K) d=
          normalizeInlet rotation (Fields.inlet E t (K+d.val)) := by
  have hp := fields_encoded_ports E h t K ht hK ho
  have hn := normalized_code_ports rotation t (FinitePhysicalGraph.encodedRow E t K)
  refine ⟨hn.1,?_⟩
  intro d
  simpa only [(hp.2 d).1,(hp.2 d).2] using hn.2 d

/-- Inverse readouts retain raw physical mask semantics under every rotation.
Only source-row laws are used; a closing target with no outgoing source law
must keep its separate terminal premises. -/
theorem fields_denormalized_ports {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K) :
    readPhase (normalizedEncodedRow E rotation t K)%2=t%2 ∧
      ∀ d : Fin 3,
        denormalizedReadColumn rotation
          (normalizedEncodedRow E rotation t K) d=
            Fields.column E t (K+d.val) ∧
        denormalizedReadLow rotation
          (normalizedEncodedRow E rotation t K) d=
            Fields.inlet E t (K+d.val) := by
  have hp := fields_normalized_ports E h rotation t K ht hK ho
  refine ⟨hp.1,?_⟩
  intro d
  constructor
  · change normalizeCoefficient rotation
      (readColumn (normalizedEncodedRow E rotation t K) d)=
        Fields.column E t (K+d.val)
    rw [(hp.2 d).1]
    exact coefficient_involution rotation _ (Physical.column_bound E h t (K+d.val) ht)
  · change normalizeInlet rotation
      (readLow (normalizedEncodedRow E rotation t K) d)=
        Fields.inlet E t (K+d.val)
    rw [(hp.2 d).2]
    exact inlet_involution rotation _ (Physical.inlet_bound E h t (K+d.val) ht)

/-- First228 specialization with a genuine source horizon t+1. -/
theorem first228_denormalized_ports
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t K : Nat)
    (hK : K+5<(Q 0).length) (ho : origin t+1≤K) :
    readPhase (normalizedEncodedRow (edge228 Q) rotation t K)%2=t%2 ∧
      ∀ d : Fin 3,
        denormalizedReadColumn rotation
          (normalizedEncodedRow (edge228 Q) rotation t K) d=
            Fields.column (edge228 Q) t (K+d.val) ∧
        denormalizedReadLow rotation
          (normalizedEncodedRow (edge228 Q) rotation t K) d=
            Fields.inlet (edge228 Q) t (K+d.val) := by
  exact fields_denormalized_ports (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+1)) rotation t K
    (by omega) hK ho

#print axioms normalized_code_ports
#print axioms fields_normalized_code_eq
#print axioms fields_normalized_ports
#print axioms fields_denormalized_ports
#print axioms first228_denormalized_ports

end UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts
