import P196.UniformSixRelaxationProbe.FiniteConcreteEncodedEightWordMonitors

/-! Exact transport of the two eight-word monitors through an even phase shift.
The vertex, its three coefficient readouts, and its three inlet readouts stay
fixed. Only the stored six-phase coordinate changes. This removes the need
for literal raw-code equality in the even, uncomplemented normalization case.
An odd rotation's coefficient/inlet complement is a separate obligation. -/

namespace UniformSixRelaxationProbe.FiniteEvenShiftedEightWordMonitors

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteEncodedEightWordMonitors FiniteFourteenStateEightWordMonitor
open FiniteConcreteEncodedEightWordMonitors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

universe u

def rephase (offset code : Nat) : Nat :=
  StationaryGraphCertificate.encode
    ⟨(readPhase code+offset)%6,Nat.mod_lt _ (by decide)⟩
    (StationaryGraphCertificate.vertexOf code)

/-- Re-encoding changes exactly the phase coordinate. The decoder is total. -/
theorem rephase_readouts (offset code : Nat) :
    readPhase (rephase offset code)=(readPhase code+offset)%6 ∧
      ∀ d : Fin 3,
        readColumn (rephase offset code) d=readColumn code d ∧
        readLow (rephase offset code) d=readLow code d := by
  let v := StationaryGraphCertificate.vertexOf code
  let p : StationaryTripleCycle.Phase :=
    ⟨(readPhase code+offset)%6,Nat.mod_lt _ (by decide)⟩
  have hb : StationaryGraphCertificate.Bounded v :=
    StationaryGraphCertificate.vertexOf_bounded code
  have hp : StationaryGraphCertificate.phaseOf (rephase offset code)=p :=
    StationaryGraphCertificate.phaseOf_encode p v hb
  have hv : StationaryGraphCertificate.vertexOf (rephase offset code)=v :=
    StationaryGraphCertificate.vertexOf_encode p v hb
  constructor
  · change (StationaryGraphCertificate.phaseOf (rephase offset code)).val=_
    rw [hp]
    rfl
  · intro d
    simp only [readColumn,readLow,hv]
    constructor <;> rfl

/-- Every even shift preserves the absolute parity used by both masks. -/
theorem rephase_even_readouts (offset code : Nat) (he : offset%2=0) :
    readPhase (rephase offset code)%2=readPhase code%2 ∧
      ∀ d : Fin 3,
        readColumn (rephase offset code) d=readColumn code d ∧
        readLow (rephase offset code) d=readLow code d := by
  obtain ⟨hp,hv⟩ := rephase_readouts offset code
  refine ⟨?_,hv⟩
  rw [hp,Nat.mod_mod_of_dvd _ (by decide : 2∣6),
    Nat.add_mod,he,Nat.add_zero,Nat.mod_mod]

private theorem rephase_predicate (offset code : Nat) (he : offset%2=0)
    (d : Column) (variant : Bool) (j : Nat) :
    predicate variant j (tokenAt (codeObservation (rephase offset code)) d) ↔
      predicate variant j (tokenAt (codeObservation code) d) := by
  obtain ⟨hp,hv⟩ := rephase_even_readouts offset code he
  change (readColumn (rephase offset code) d=
      FinitePhysicalEightWordMonitors.wordValue variant j ∧
    (j=0 → readPhase (rephase offset code)%2=0) ∧
    (variant=false ∧ j=2 → readLow (rephase offset code) d=0)) ↔
    (readColumn code d=FinitePhysicalEightWordMonitors.wordValue variant j ∧
    (j=0 → readPhase code%2=0) ∧
    (variant=false ∧ j=2 → readLow code d=0))
  rw [hp,(hv d).1,(hv d).2]

private theorem delta_of_predicate_eq (q : State) (x y : Token)
    (h : ∀ variant j, predicate variant j x=predicate variant j y) :
    delta q x=delta q y := by
  simp only [delta,h]

private theorem hit_of_predicate_eq (q : State) (x y : Token)
    (h : ∀ variant j, predicate variant j x=predicate variant j y) :
    hitCode q x=hitCode q y := by
  simp only [hitCode,h]

/-- The actual packed transition is identical, not merely equivalent after
forgetting monitor state. This applies to every state and every core code. -/
theorem rephase_code_delta {α : Type u} (offset : Nat) (he : offset%2=0)
    (code : α → Nat) (q : PackedState) (x : α) :
    codeDelta (fun y => rephase offset (code y)) q x=codeDelta code q x := by
  unfold codeDelta packedDelta
  apply congrArg pack
  funext d
  apply delta_of_predicate_eq
  intro variant j
  exact propext (rephase_predicate offset (code x) he d variant j)

/-- The separate rejection predicate is identical under the same shift. -/
theorem rephase_code_monitorOK {α : Type u} (offset : Nat) (he : offset%2=0)
    (code : α → Nat) (q : PackedState) (x : α) :
    codeMonitorOK (fun y => rephase offset (code y)) q x ↔
      codeMonitorOK code q x := by
  have hh : ∀ d : Column,
      hitCode (digit q d) (tokenAt (codeObservation (rephase offset (code x))) d)=
        hitCode (digit q d) (tokenAt (codeObservation (code x)) d) := by
    intro d
    apply hit_of_predicate_eq
    intro variant j
    exact propext (rephase_predicate offset (code x) he d variant j)
  unfold codeMonitorOK packedMonitorOK monitorOK
  simp only [hh]

/-- A finite stream may carry an even-shifted actual-row code instead of the
literal raw code. Its concrete monitor remains physically admissible. -/
theorem fields_rephased_code_packed_monitorOK {α : Type u} {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n offset : Nat)
    (he : offset%2=0) (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=rephase offset (FinitePhysicalGraph.encodedRow E (s+j) K)) :
    ∀ t, t<n →
      codeMonitorOK code
        (FinitePrefixMonitor.encodedScan (codeDelta code) packedReset a t)
        (a t) := by
  have ports : ∀ j, j<n →
      readPhase (code (a j))%2=(s+j)%2 ∧
      ∀ d : Fin 3,
        readColumn (code (a j)) d=Fields.column E (s+j) (K+d.val) ∧
        readLow (code (a j)) d=Fields.inlet E (s+j) (K+d.val) := by
    intro j hj
    have hs := ho (s+j) (by omega) (by omega)
    have raw := fields_encoded_ports E h (s+j) K (by omega) hK (by omega)
    have shifted := rephase_even_readouts offset
      (FinitePhysicalGraph.encodedRow E (s+j) K) he
    rw [hcode j hj]
    exact ⟨shifted.1.trans raw.1,fun d =>
      ⟨(shifted.2 d).1.trans (raw.2 d).1,
       (shifted.2 d).2.trans (raw.2 d).2⟩⟩
  exact FinitePhysicalEightWordMonitors.fields_family_monitorOK
    E h s K n ht hK ho a
    (fun x => readPhase (code x))
    (fun x d => readColumn (code x) d)
    (fun x d => readLow (code x) d)
    (fun j hj => (ports j hj).1)
    (fun j hj d => ((ports j hj).2 d).1)
    (fun j hj d => ((ports j hj).2 d).2)
    familyVariant familyColumn (codeDelta code) packedReset
    packedDecode (codeMonitorOK code)
    packed_decode_reset (code_decode_step code) (code_monitorOK_iff code)

theorem first228_rephased_code_packed_monitorOK {α : Type u}
    (Q : Nat → List Nat) (hQ : First228 Q) (s K n offset : Nat)
    (he : offset%2=0) (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → α) (code : α → Nat)
    (hcode : ∀ j, j<n →
      code (a j)=rephase offset (FinitePhysicalGraph.encodedRow (edge228 Q) (s+j) K)) :
    ∀ t, t<n →
      codeMonitorOK code
        (FinitePrefixMonitor.encodedScan (codeDelta code) packedReset a t)
        (a t) := by
  exact fields_rephased_code_packed_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n)) s K n offset he
    (Nat.le_refl _) hK ho a code hcode

#print axioms rephase_readouts
#print axioms rephase_even_readouts
#print axioms rephase_code_delta
#print axioms rephase_code_monitorOK
#print axioms fields_rephased_code_packed_monitorOK
#print axioms first228_rephased_code_packed_monitorOK

end UniformSixRelaxationProbe.FiniteEvenShiftedEightWordMonitors
