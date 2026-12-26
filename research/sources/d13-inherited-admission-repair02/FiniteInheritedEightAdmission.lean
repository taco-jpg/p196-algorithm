import P196.UniformSixRelaxationProbe.FiniteThreeColumnCodec
import P196.UniformSixRelaxationProbe.FinitePhysicalInheritedSingletonMonitors
import P196.UniformSixRelaxationProbe.FinitePhysicalInheritedMaskMonitors

/-! The exact eight inherited component states on one actual observation stream.
The component radices, three-column order, parity conventions, masks, terminal
tests and real low inlets are retained. All components start empty ONCE.
The state at a later time is the full scan; it is not reset at each five-row
suffix. Physical admission uses the common sufficient margin origin+6<=K.
This module does not claim stored-parent coverage, canonical-seed lookup,
retained-edge completeness, Entry, or a physical realization. -/
namespace UniformSixRelaxationProbe.FiniteInheritedEightAdmission
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

abbrev Token := FiniteFourteenStateEightWordMonitor.Token
abbrev Observation := FiniteFourteenStateEightWordMonitor.Observation
abbrev Column := Fin 3

def tokens (x : Observation) : FiniteThreeColumnCodec.Observation Token :=
  FiniteFourteenStateEightWordMonitor.tokenAt x

def firstReset : FiniteThreeColumnCodec.PackedState 8 :=
  FiniteThreeColumnCodec.packedReset (FiniteSingletonPrefixCodec.reset (m:=8) (by decide))

def firstStep (q : FiniteThreeColumnCodec.PackedState 8) (x : Observation) :
    FiniteThreeColumnCodec.PackedState 8 :=
  FiniteThreeColumnCodec.packedDelta (by decide) (FiniteSingletonPrefixCodec.delta (m:=8) (by decide) FiniteSingletonPrefixCodec.firstPredicate) q (tokens x)

def firstAllowed (q : FiniteThreeColumnCodec.PackedState 8) (x : Observation) : Prop :=
  FiniteThreeColumnCodec.packedMonitorOK (by decide) (FiniteSingletonPrefixCodec.monitorOK FiniteSingletonPrefixCodec.firstPredicate) q (tokens x)

def secondReset : FiniteThreeColumnCodec.PackedState 8 :=
  FiniteThreeColumnCodec.packedReset (FiniteSingletonPrefixCodec.reset (m:=8) (by decide))

def secondStep (q : FiniteThreeColumnCodec.PackedState 8) (x : Observation) :
    FiniteThreeColumnCodec.PackedState 8 :=
  FiniteThreeColumnCodec.packedDelta (by decide) (FiniteSingletonPrefixCodec.delta (m:=8) (by decide) FiniteSingletonPrefixCodec.secondPredicate) q (tokens x)

def secondAllowed (q : FiniteThreeColumnCodec.PackedState 8) (x : Observation) : Prop :=
  FiniteThreeColumnCodec.packedMonitorOK (by decide) (FiniteSingletonPrefixCodec.monitorOK FiniteSingletonPrefixCodec.secondPredicate) q (tokens x)

def twelveReset : FiniteThreeColumnCodec.PackedState 12 :=
  FiniteThreeColumnCodec.packedReset (FiniteSingletonPrefixCodec.reset (m:=12) (by decide))

def twelveStep (q : FiniteThreeColumnCodec.PackedState 12) (x : Observation) :
    FiniteThreeColumnCodec.PackedState 12 :=
  FiniteThreeColumnCodec.packedDelta (by decide) (FiniteSingletonPrefixCodec.delta (m:=12) (by decide) FiniteSingletonPrefixCodec.twelvePredicate) q (tokens x)

def twelveAllowed (q : FiniteThreeColumnCodec.PackedState 12) (x : Observation) : Prop :=
  FiniteThreeColumnCodec.packedMonitorOK (by decide) (FiniteSingletonPrefixCodec.monitorOK FiniteSingletonPrefixCodec.twelvePredicate) q (tokens x)

def binaryReset : FiniteThreeColumnCodec.PackedState 9 :=
  FiniteThreeColumnCodec.packedReset FiniteBinaryLastIntervalCodec.reset

def binaryStep (q : FiniteThreeColumnCodec.PackedState 9) (x : Observation) :
    FiniteThreeColumnCodec.PackedState 9 :=
  FiniteThreeColumnCodec.packedDelta (by decide) FiniteBinaryLastIntervalCodec.delta q (tokens x)

def binaryAllowed (q : FiniteThreeColumnCodec.PackedState 9) (x : Observation) : Prop :=
  FiniteThreeColumnCodec.packedMonitorOK (by decide) FiniteBinaryLastIntervalCodec.monitorOK q (tokens x)

def tripleReset : FiniteThreeColumnCodec.PackedState 128 :=
  FiniteThreeColumnCodec.packedReset FiniteInheritedTripleZeroMaskCodec.reset

def tripleStep (q : FiniteThreeColumnCodec.PackedState 128) (x : Observation) :
    FiniteThreeColumnCodec.PackedState 128 :=
  FiniteThreeColumnCodec.packedDelta (by decide) FiniteInheritedTripleZeroMaskCodec.delta q (tokens x)

def tripleAllowed (q : FiniteThreeColumnCodec.PackedState 128) (x : Observation) : Prop :=
  FiniteThreeColumnCodec.packedMonitorOK (by decide) FiniteInheritedTripleZeroMaskCodec.monitorOK q (tokens x)

def ninthReset : FiniteThreeColumnCodec.PackedState 4096 :=
  FiniteThreeColumnCodec.packedReset FiniteInheritedNinthMaskCodec.reset

def ninthStep (q : FiniteThreeColumnCodec.PackedState 4096) (x : Observation) :
    FiniteThreeColumnCodec.PackedState 4096 :=
  FiniteThreeColumnCodec.packedDelta (by decide) FiniteInheritedNinthMaskCodec.delta q (tokens x)

def ninthAllowed (q : FiniteThreeColumnCodec.PackedState 4096) (x : Observation) : Prop :=
  FiniteThreeColumnCodec.packedMonitorOK (by decide) FiniteInheritedNinthMaskCodec.monitorOK q (tokens x)

def highReset : FiniteThreeColumnCodec.PackedState 128 :=
  FiniteThreeColumnCodec.packedReset FiniteInheritedHighTailMaskCodec.reset

def highStep (q : FiniteThreeColumnCodec.PackedState 128) (x : Observation) :
    FiniteThreeColumnCodec.PackedState 128 :=
  FiniteThreeColumnCodec.packedDelta (by decide) FiniteInheritedHighTailMaskCodec.delta q (tokens x)

def highAllowed (q : FiniteThreeColumnCodec.PackedState 128) (x : Observation) : Prop :=
  FiniteThreeColumnCodec.packedMonitorOK (by decide) FiniteInheritedHighTailMaskCodec.monitorOK q (tokens x)

structure State where
  first : FiniteThreeColumnCodec.PackedState 8
  second : FiniteThreeColumnCodec.PackedState 8
  twelve : FiniteThreeColumnCodec.PackedState 12
  binary : FiniteThreeColumnCodec.PackedState 9
  triple : FiniteThreeColumnCodec.PackedState 128
  ninth : FiniteThreeColumnCodec.PackedState 4096
  high : FiniteThreeColumnCodec.PackedState 128
  fourteen : FiniteFourteenStateEightWordMonitor.PackedState

def reset : State :=
  ⟨firstReset,secondReset,twelveReset,binaryReset,tripleReset,ninthReset,highReset,
    FiniteFourteenStateEightWordMonitor.packedReset⟩

def step (q : State) (x : Observation) : State :=
  ⟨firstStep q.first x,
    secondStep q.second x,
    twelveStep q.twelve x,
    binaryStep q.binary x,
    tripleStep q.triple x,
    ninthStep q.ninth x,
    highStep q.high x,
    FiniteFourteenStateEightWordMonitor.packedDelta q.fourteen x⟩

def stateAt (a : Nat → Observation) (t : Nat) : State :=
  ⟨FinitePrefixMonitor.encodedScan firstStep firstReset a t,
    FinitePrefixMonitor.encodedScan secondStep secondReset a t,
    FinitePrefixMonitor.encodedScan twelveStep twelveReset a t,
    FinitePrefixMonitor.encodedScan binaryStep binaryReset a t,
    FinitePrefixMonitor.encodedScan tripleStep tripleReset a t,
    FinitePrefixMonitor.encodedScan ninthStep ninthReset a t,
    FinitePrefixMonitor.encodedScan highStep highReset a t,
    FinitePrefixMonitor.encodedScan FiniteFourteenStateEightWordMonitor.packedDelta FiniteFourteenStateEightWordMonitor.packedReset a t⟩

def Allowed (q : State) (x : Observation) : Prop :=
  firstAllowed q.first x ∧
  secondAllowed q.second x ∧
  twelveAllowed q.twelve x ∧
  binaryAllowed q.binary x ∧
  tripleAllowed q.triple x ∧
  ninthAllowed q.ninth x ∧
  highAllowed q.high x ∧
  FiniteFourteenStateEightWordMonitor.packedMonitorOK q.fourteen x

theorem stateAt_zero (a : Nat → Observation) : stateAt a 0=reset := by rfl

theorem stateAt_step (a : Nat → Observation) (t : Nat) :
    stateAt a (t+1)=step (stateAt a t) (a t) := by rfl

/-- Five observations from the one empty state, with every original component. -/
theorem stateAt_five (a : Nat → Observation) :
    stateAt a 5=
      step (step (step (step (step reset (a 0)) (a 1)) (a 2)) (a 3)) (a 4) := by
  rfl

private theorem single_packed_admission {b m : Nat} (hb : 0<b)
    (p : Nat → Token → Prop) (delta : Fin b → Token → Fin b) (seed : Fin b)
    (decode : Fin b → Nat → Prop) (monitorOK : Fin b → Token → Prop)
    (xs : Nat → FiniteThreeColumnCodec.Observation Token) (n : Nat)
    (hm : 2≤m) (hseed : decode seed=FinitePrefixMonitor.empty)
    (hstep : ∀ q x, decode (delta q x)=FinitePrefixMonitor.step m p (decode q) x)
    (hallow : ∀ q x, monitorOK q x ↔ ¬FinitePrefixMonitor.hit m p (decode q) x)
    (hNo : ∀ d : Column, FinitePrefixMonitor.NoWord m p (fun j => xs j d) n) :
    ∀ t, t<n →
      FiniteThreeColumnCodec.packedMonitorOK hb monitorOK
        (FinitePrefixMonitor.encodedScan (FiniteThreeColumnCodec.packedDelta hb delta)
          (FiniteThreeColumnCodec.packedReset seed) xs t) (xs t) := by
  apply FiniteThreeColumnCodec.packed_scan_monitorOK hb
    (fun _ : Fin 1 => m) (fun _ => p) delta seed (fun q _ => decode q)
    monitorOK xs n (fun _ => hm) (fun _ => hseed) (fun q x _ => hstep q x)
  · intro q x
    rw [hallow]
    constructor
    · intro hh _
      exact hh
    · intro hh
      exact hh 0
  · intro i
    exact hNo (FiniteThreeColumnCodec.familyColumn i)

/-- Physical necessity for all eight retained monitor components.
Only the explicitly supplied finite interval is observed. Every component
uses the same E, K, phase and actual inlet; no terminal inlet is reset. -/
theorem fields_all_admitted {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=Fields.inlet E (s+j) (K+d.val)) :
    ∀ t, t<n → Allowed (stateAt a t) (a t) := by
  have firstNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 8 FiniteSingletonPrefixCodec.firstPredicate (fun j => tokens (a j) d) n := by
    intro d
    have hd := d.isLt
    exact FinitePhysicalInheritedSingletonMonitors.fields_first_noWord
      E h s (K+d.val) n ht (by omega)
      (by intro u hu hu'; have hh := ho u hu hu'; omega)
      (fun j => tokens (a j) d) hphase
      (fun j hj => hcolumn j hj d) (fun j hj => hinlet j hj d)
  have firstOK := single_packed_admission (m:=8) (by decide : 0<8)
    FiniteSingletonPrefixCodec.firstPredicate (FiniteSingletonPrefixCodec.delta (m:=8) (by decide) FiniteSingletonPrefixCodec.firstPredicate) (FiniteSingletonPrefixCodec.reset (m:=8) (by decide))
    FiniteSingletonPrefixCodec.decode (FiniteSingletonPrefixCodec.monitorOK FiniteSingletonPrefixCodec.firstPredicate) (fun j => tokens (a j)) n (by decide)
    (FiniteSingletonPrefixCodec.decode_reset (by decide))
    (FiniteSingletonPrefixCodec.decode_step (by decide) FiniteSingletonPrefixCodec.firstPredicate FiniteSingletonPrefixCodec.first_head_separated)
    (FiniteSingletonPrefixCodec.monitorOK_iff (by decide) FiniteSingletonPrefixCodec.firstPredicate) firstNo
  have secondNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 8 FiniteSingletonPrefixCodec.secondPredicate (fun j => tokens (a j) d) n := by
    intro d
    have hd := d.isLt
    exact FinitePhysicalInheritedSingletonMonitors.fields_second_noWord
      E h s (K+d.val) n ht (by omega)
      (by intro u hu hu'; have hh := ho u hu hu'; omega)
      (fun j => tokens (a j) d) hphase
      (fun j hj => hcolumn j hj d) (fun j hj => hinlet j hj d)
  have secondOK := single_packed_admission (m:=8) (by decide : 0<8)
    FiniteSingletonPrefixCodec.secondPredicate (FiniteSingletonPrefixCodec.delta (m:=8) (by decide) FiniteSingletonPrefixCodec.secondPredicate) (FiniteSingletonPrefixCodec.reset (m:=8) (by decide))
    FiniteSingletonPrefixCodec.decode (FiniteSingletonPrefixCodec.monitorOK FiniteSingletonPrefixCodec.secondPredicate) (fun j => tokens (a j)) n (by decide)
    (FiniteSingletonPrefixCodec.decode_reset (by decide))
    (FiniteSingletonPrefixCodec.decode_step (by decide) FiniteSingletonPrefixCodec.secondPredicate FiniteSingletonPrefixCodec.second_head_separated)
    (FiniteSingletonPrefixCodec.monitorOK_iff (by decide) FiniteSingletonPrefixCodec.secondPredicate) secondNo
  have twelveNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 12 FiniteSingletonPrefixCodec.twelvePredicate (fun j => tokens (a j) d) n := by
    intro d
    have hd := d.isLt
    exact FinitePhysicalInheritedSingletonMonitors.fields_twelve_noWord
      E h s (K+d.val) n ht (by omega)
      (by intro u hu hu'; have hh := ho u hu hu'; omega)
      (fun j => tokens (a j) d) hphase
      (fun j hj => hcolumn j hj d) (fun j hj => hinlet j hj d)
  have twelveOK := single_packed_admission (m:=12) (by decide : 0<12)
    FiniteSingletonPrefixCodec.twelvePredicate (FiniteSingletonPrefixCodec.delta (m:=12) (by decide) FiniteSingletonPrefixCodec.twelvePredicate) (FiniteSingletonPrefixCodec.reset (m:=12) (by decide))
    FiniteSingletonPrefixCodec.decode (FiniteSingletonPrefixCodec.monitorOK FiniteSingletonPrefixCodec.twelvePredicate) (fun j => tokens (a j)) n (by decide)
    (FiniteSingletonPrefixCodec.decode_reset (by decide))
    (FiniteSingletonPrefixCodec.decode_step (by decide) FiniteSingletonPrefixCodec.twelvePredicate FiniteSingletonPrefixCodec.twelve_head_separated)
    (FiniteSingletonPrefixCodec.monitorOK_iff (by decide) FiniteSingletonPrefixCodec.twelvePredicate) twelveNo
  have binaryNo : ∀ d : Column, ∀ v : FiniteBinaryLastIntervalCodec.Variant,
      FinitePrefixMonitor.NoWord 8 (FiniteBinaryLastIntervalCodec.familyPredicate v)
        (fun j => tokens (a j) d) n := by
    intro d
    exact FinitePhysicalInheritedMaskMonitors.fields_binary_family_noWord
      E h s K n d ht hK
      (by intro u hu hu'; have hh := ho u hu hu'; omega)
      (fun j => tokens (a j) d) hphase
      (fun j hj => hcolumn j hj d) (fun j hj => hinlet j hj d)
  have binaryOK := FiniteThreeColumnCodec.packed_scan_monitorOK (by decide : 0<9)
    (fun _ : FiniteBinaryLastIntervalCodec.Variant => 8) FiniteBinaryLastIntervalCodec.familyPredicate
    FiniteBinaryLastIntervalCodec.delta FiniteBinaryLastIntervalCodec.reset FiniteBinaryLastIntervalCodec.decode FiniteBinaryLastIntervalCodec.monitorOK
    (fun j => tokens (a j)) n (fun _ => (by decide : 2 ≤ (8 : Nat)))
    FiniteBinaryLastIntervalCodec.decode_reset FiniteBinaryLastIntervalCodec.decode_step FiniteBinaryLastIntervalCodec.monitorOK_iff
    (fun i => binaryNo (FiniteThreeColumnCodec.familyColumn i) (FiniteThreeColumnCodec.familyVariant i))
  have tripleNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 8 FiniteInheritedTripleZeroMaskCodec.predicate (fun j => tokens (a j) d) n := by
    intro d
    exact FinitePhysicalInheritedMaskMonitors.fields_triple_noWord
      E h s K n d ht hK
      (by intro u hu hu'; have hh := ho u hu hu'; omega)
      (fun j => tokens (a j) d) hphase
      (fun j hj => hcolumn j hj d) (fun j hj => hinlet j hj d)
  have tripleOK := single_packed_admission (m:=8) (by decide : 0<128)
    FiniteInheritedTripleZeroMaskCodec.predicate FiniteInheritedTripleZeroMaskCodec.delta FiniteInheritedTripleZeroMaskCodec.reset
    FiniteInheritedTripleZeroMaskCodec.decode FiniteInheritedTripleZeroMaskCodec.monitorOK (fun j => tokens (a j)) n (by decide)
    FiniteInheritedTripleZeroMaskCodec.decode_reset FiniteInheritedTripleZeroMaskCodec.decode_step FiniteInheritedTripleZeroMaskCodec.monitorOK_iff tripleNo
  have ninthNo : ∀ d : Column, ∀ v : FiniteInheritedNinthMaskCodec.Variant,
      FinitePrefixMonitor.NoWord 9 (FiniteInheritedNinthMaskCodec.familyPredicate v)
        (fun j => tokens (a j) d) n := by
    intro d
    exact FinitePhysicalInheritedMaskMonitors.fields_ninth_family_noWord
      E h s K n d ht hK
      (by intro u hu hu'; have hh := ho u hu hu'; omega)
      (fun j => tokens (a j) d) hphase
      (fun j hj => hcolumn j hj d) (fun j hj => hinlet j hj d)
  have ninthOK := FiniteThreeColumnCodec.packed_scan_monitorOK (by decide : 0<4096)
    (fun _ : FiniteInheritedNinthMaskCodec.Variant => 9) FiniteInheritedNinthMaskCodec.familyPredicate
    FiniteInheritedNinthMaskCodec.delta FiniteInheritedNinthMaskCodec.reset FiniteInheritedNinthMaskCodec.decode FiniteInheritedNinthMaskCodec.monitorOK
    (fun j => tokens (a j)) n (fun _ => (by decide : 2 ≤ (9 : Nat)))
    FiniteInheritedNinthMaskCodec.decode_reset FiniteInheritedNinthMaskCodec.decode_step FiniteInheritedNinthMaskCodec.monitorOK_iff
    (fun i => ninthNo (FiniteThreeColumnCodec.familyColumn i) (FiniteThreeColumnCodec.familyVariant i))
  have highNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 8 FiniteInheritedHighTailMaskCodec.predicate (fun j => tokens (a j) d) n := by
    intro d
    exact FinitePhysicalInheritedMaskMonitors.fields_high_noWord
      E h s K n d ht hK
      (by intro u hu hu'; have hh := ho u hu hu'; omega)
      (fun j => tokens (a j) d) hphase
      (fun j hj => hcolumn j hj d) (fun j hj => hinlet j hj d)
  have highOK := single_packed_admission (m:=8) (by decide : 0<128)
    FiniteInheritedHighTailMaskCodec.predicate FiniteInheritedHighTailMaskCodec.delta FiniteInheritedHighTailMaskCodec.reset
    FiniteInheritedHighTailMaskCodec.decode FiniteInheritedHighTailMaskCodec.monitorOK (fun j => tokens (a j)) n (by decide)
    FiniteInheritedHighTailMaskCodec.decode_reset FiniteInheritedHighTailMaskCodec.decode_step FiniteInheritedHighTailMaskCodec.monitorOK_iff highNo
  have fourteenOK := FiniteFourteenStateEightWordMonitor.fields_packed_monitorOK
    E h s K n ht hK
    (by intro u hu hu'; have hh := ho u hu hu'; omega)
    a hphase hcolumn hinlet
  intro t ht'
  exact ⟨firstOK t ht',secondOK t ht',twelveOK t ht',binaryOK t ht',tripleOK t ht',ninthOK t ht',highOK t ht',fourteenOK t ht'⟩

theorem first228_all_admitted
    (Q : Nat → List Nat) (hQ : First228 Q) (s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n → origin u+6≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=Fields.column (edge228 Q) (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=Fields.inlet (edge228 Q) (s+j) (K+d.val)) :
    ∀ t, t<n → Allowed (stateAt a t) (a t) := by
  exact fields_all_admitted (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n)) s K n
    (Nat.le_refl _) hK ho a hphase hcolumn hinlet

#print axioms stateAt_zero
#print axioms stateAt_step
#print axioms stateAt_five
#print axioms fields_all_admitted
#print axioms first228_all_admitted
end UniformSixRelaxationProbe.FiniteInheritedEightAdmission
