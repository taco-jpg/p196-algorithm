import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts
import P196.UniformSixRelaxationProbe.FiniteNormalizedComputedEdges

/-!
High and right readouts for the same normalized observed source row.
The only prescribed right coefficient is the actual source column K+3.
The accepted six-value reset removes the farther high-carry dependency.
No target source law, hidden return, saved membership, or physical Entry
is inferred. This source remains pending actual native verification.
-/
namespace UniformSixRelaxationProbe.FiniteNormalizedFullPorts

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryClockComplement FiniteNormalizedFieldReadouts
open FiniteEncodedEightWordMonitors
open FiniteNormalizedComputedEdges (observedCode)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def readHigh (code : Nat) (d : Fin 3) : Nat :=
  if d.val=0 then highW (phaseOf code) (vertexOf code)
  else if d.val=1 then highZ (phaseOf code) (vertexOf code)
  else highX (phaseOf code) (vertexOf code)

def readRight (code : Nat) (d : Fin 3) : Nat :=
  if d.val=0 then (vertexOf code).z
  else if d.val=1 then (vertexOf code).x
  else uniform (phaseOf code).val

private theorem normalized_phase_decode (rotation t code : Nat) :
    phaseOf (normalizeCode rotation t code)=normalizedPhase rotation t := by
  unfold normalizeCode
  apply phaseOf_encode
  have hb := vertexOf_bounded code
  by_cases he : rotation%2=0
  · simpa only [normalizeVertex,if_pos he] using hb
  · unfold Bounded
    simp only [normalizeVertex,if_neg he,complementVertex]
    exact ⟨Nat.sub_le 18 (vertexOf code).w,
      Nat.sub_le 18 (vertexOf code).z,
      Nat.sub_le 18 (vertexOf code).x,Nat.sub_le 1 (vertexOf code).b⟩

private theorem uniform_complement (t : Nat) :
    uniform (t+3)=18-uniform t := by
  have hc : ∀ p : Phase, uniform (p.val+3)=18-uniform p.val := by
    decide +kernel
  simpa only [uniform,Nat.add_mod,Nat.mod_mod] using
    hc ⟨t%6,Nat.mod_lt _ (by decide)⟩

private theorem uniform_normalized (rotation t : Nat) :
    uniform (normalizedPhase rotation t).val=
      normalizeCoefficient rotation (sixValue rotation t) := by
  have hp : uniform (normalizedPhase rotation t).val=
      uniform (t+clockOffset rotation) := by
    simp only [normalizedPhase,phase,uniform,Nat.mod_mod]
  rw [hp]
  change uniform (t+clockOffset rotation)=
    normalizeCoefficient rotation (uniform (t+rotation))
  by_cases he : rotation%2=0
  · simp only [clockOffset,normalizeCoefficient,if_pos he,Nat.add_zero]
  · simpa only [clockOffset,normalizeCoefficient,if_neg he,Nat.add_assoc] using
      uniform_complement (t+rotation)

private theorem six_ne_nine (rotation t : Nat) :
    sixValue rotation t≠9 := by
  change uniform (t+rotation)≠9
  have hc : ∀ p : Phase, uniform p.val≠9 := by decide +kernel
  simpa only [uniform,Nat.mod_mod] using
    hc ⟨(t+rotation)%6,Nat.mod_lt _ (by decide)⟩

private theorem normalized_top_quotient (rotation q : Nat)
    (hq : q≤18) (hn : q≠9) :
    normalizeCoefficient rotation q/10=normalizeInlet rotation (q/10) := by
  by_cases he : rotation%2=0
  · simp only [normalizeCoefficient,normalizeInlet,if_pos he]
  · simp only [normalizeCoefficient,normalizeInlet,if_neg he]
    omega

private theorem normalized_carry (rotation q b : Nat)
    (hq : q≤18) (hb : b≤1) :
    (normalizeCoefficient rotation q+normalizeInlet rotation b)/10=
      normalizeInlet rotation ((q+b)/10) := by
  by_cases he : rotation%2=0
  · simp only [normalizeCoefficient,normalizeInlet,if_pos he]
  · simp only [normalizeCoefficient,normalizeInlet,if_neg he]
    simpa using congrArg Prod.snd
      (P196.PaperCarryCentralizer.complement_column
        (b := 10) (p := q) (c := b) (by decide) hq hb)

/-- Exact high carries and right coefficients of the normalized source.
Only the current source row and its uniform K+3 coefficient are used. -/
theorem fields_normalized_high_right {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K)
    (hu : Fields.column E t (K+3)=sixValue rotation t) :
    ∀ d : Fin 3,
      readHigh (normalizedEncodedRow E rotation t K) d=
        normalizeInlet rotation (Fields.high E t (K+d.val)) ∧
      readRight (normalizedEncodedRow E rotation t K) d=
        normalizeCoefficient rotation (Fields.column E t (K+d.val+1)) := by
  let code := normalizedEncodedRow E rotation t K
  have hp := fields_normalized_ports E h rotation t K ht hK ho
  have hphase : phaseOf code=normalizedPhase rotation t :=
    normalized_phase_decode rotation t (FinitePhysicalGraph.encodedRow E t K)
  have hw : (vertexOf code).w=
      normalizeCoefficient rotation (Fields.column E t K) := by
    simpa only [readColumn,Nat.add_zero] using (hp.2 (0 : Fin 3)).1
  have hz : (vertexOf code).z=
      normalizeCoefficient rotation (Fields.column E t (K+1)) := by
    simpa only [readColumn] using (hp.2 (1 : Fin 3)).1
  have hx : (vertexOf code).x=
      normalizeCoefficient rotation (Fields.column E t (K+2)) := by
    simpa only [readColumn] using (hp.2 (2 : Fin 3)).1
  have hreset : Fields.high E t (K+3)=sixValue rotation t/10 := by
    have hs : Fields.high E t (K+3)=
        (Fields.column E t (K+3)+Fields.high E t (K+4))/10 :=
      Physical.high_step E h t (K+3) ht (by omega) (by omega)
    rw [hu] at hs
    exact hs.trans (six_reset rotation t _ (Physical.high_bound E h t (K+4) ht))
  have hbound : sixValue rotation t≤18 := by
    rw [← hu]
    exact Physical.column_bound E h t (K+3) ht
  have htop : uniform (phaseOf code).val/10=
      normalizeInlet rotation (Fields.high E t (K+3)) := by
    rw [hphase,uniform_normalized,hreset]
    exact normalized_top_quotient rotation (sixValue rotation t)
      hbound (six_ne_nine rotation t)
  have ehx : Fields.high E t (K+2)=
      (Fields.column E t (K+2)+Fields.high E t (K+3))/10 :=
    Physical.high_step E h t (K+2) ht (by omega) (by omega)
  have ehz : Fields.high E t (K+1)=
      (Fields.column E t (K+1)+Fields.high E t (K+2))/10 :=
    Physical.high_step E h t (K+1) ht (by omega) (by omega)
  have ehw : Fields.high E t K=
      (Fields.column E t K+Fields.high E t (K+1))/10 :=
    Physical.high_step E h t K ht (by omega) (by omega)
  have highx : highX (phaseOf code) (vertexOf code)=
      normalizeInlet rotation (Fields.high E t (K+2)) := by
    rw [highX,hx,htop,ehx]
    exact normalized_carry rotation _ _
      (Physical.column_bound E h t (K+2) ht)
      (Physical.high_bound E h t (K+3) ht)
  have highz : highZ (phaseOf code) (vertexOf code)=
      normalizeInlet rotation (Fields.high E t (K+1)) := by
    rw [highZ,hz,highx,ehz]
    exact normalized_carry rotation _ _
      (Physical.column_bound E h t (K+1) ht)
      (Physical.high_bound E h t (K+2) ht)
  have highw : highW (phaseOf code) (vertexOf code)=
      normalizeInlet rotation (Fields.high E t K) := by
    rw [highW,hw,highz,ehw]
    exact normalized_carry rotation _ _
      (Physical.column_bound E h t K ht)
      (Physical.high_bound E h t (K+1) ht)
  have rightx : uniform (phaseOf code).val=
      normalizeCoefficient rotation (Fields.column E t (K+3)) := by
    rw [hphase,uniform_normalized,hu]
  intro d
  have hd : d.val=0 ∨ d.val=1 ∨ d.val=2 := by
    have hlt := d.isLt
    omega
  rcases hd with hd | hd | hd
  · simpa only [readHigh,readRight,hd,Nat.add_zero] using And.intro highw hz
  · simpa only [readHigh,readRight,hd] using And.intro highz hx
  · simpa only [readHigh,readRight,hd] using And.intro highx rightx

/-- The same statement on the observedCode used by the physical-entry
contract. Its source coefficient and inlet are not replaced by witnesses. -/
theorem fields_observed_high_right {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t K : Nat)
    (ht : t<T) (hK : K+5<M) (ho : origin t+1≤K)
    (hu : Fields.column E t (K+3)=sixValue rotation t) :
    ∀ d : Fin 3,
      readHigh (observedCode E rotation t K) d=
        normalizeInlet rotation (Fields.high E t (K+d.val)) ∧
      readRight (observedCode E rotation t K) d=
        normalizeCoefficient rotation (Fields.column E t (K+d.val+1)) := by
  have he : normalizedEncodedRow E rotation t K=
      observedCode E rotation t K :=
    fields_normalized_code_eq E h rotation t K ht hK ho
  have hp := fields_normalized_high_right E h rotation t K ht hK ho hu
  rw [he] at hp
  exact hp

/-- First228 supplies finite laws through the genuine source t+1. -/
theorem first228_observed_high_right
    (Q : Nat → List Nat) (hQ : First228 Q) (rotation t K : Nat)
    (hK : K+5<(Q 0).length) (ho : origin t+1≤K)
    (hu : Fields.column (edge228 Q) t (K+3)=sixValue rotation t) :
    ∀ d : Fin 3,
      readHigh (observedCode (edge228 Q) rotation t K) d=
        normalizeInlet rotation (Fields.high (edge228 Q) t (K+d.val)) ∧
      readRight (observedCode (edge228 Q) rotation t K) d=
        normalizeCoefficient rotation (Fields.column (edge228 Q) t (K+d.val+1)) := by
  exact fields_observed_high_right (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (t+1))
    rotation t K (by omega) hK ho hu

#print axioms fields_normalized_high_right
#print axioms fields_observed_high_right
#print axioms first228_observed_high_right

end UniformSixRelaxationProbe.FiniteNormalizedFullPorts
