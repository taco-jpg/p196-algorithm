import P196.UniformSixRelaxationProbe.LinkedSixProductCycle
import P196.UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor
import P196.UniformSixRelaxationProbe.StationaryGraphCertificateCore

/-! Source-only template for one actual returned query12 cycle.
Result SHA256: 37bcc9f0300649e541d84b2d3bb8c0bb4e36c276331588da1dbeaab2b05d3f63.
Every accepted LinkedSixProductCycle.Certificate conjunct is retained.
All hidden twenty-one-value witnesses are exact query11 cache lookups.
The new packed monitor follows the saved states across every cycle seam;
it is not reset at each row or identified with a physical hidden stream.
The arbitrary-seed inclusion proof below reuses the imported all-prefix
decoder and hit identities to exclude both eight-row words.
Original mixed-radix IDs and observed low ports are checked explicitly.
No saved-graph coverage, SCC count, minimal period, physical realization,
all-time fixed-coordinate field model, or P196 conclusion is asserted. -/
namespace UniformSixRelaxationProbe.TwoEightWordsProductCycle
open StationaryTripleCycle
open IntervalProductTwelveCycle (Column phase6 A L H FourSupport SixSupport)

abbrev period : Nat := 12
abbrev Index := Fin period

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def cycle (t : Nat) : Row :=
  [⟨11,11,11,11,0⟩,
   ⟨4,4,4,0,0⟩,
   ⟨8,8,8,4,0⟩,
   ⟨12,16,16,9,0⟩,
   ⟨5,14,14,13,0⟩,
   ⟨9,10,10,9,1⟩,
   ⟨0,2,2,0,0⟩,
   ⟨0,2,4,0,0⟩,
   ⟨0,4,8,7,0⟩,
   ⟨7,4,12,10,0⟩,
   ⟨15,9,5,9,0⟩,
   ⟨5,5,15,10,0⟩].getD (t%period) ⟨0,0,0,0,0⟩
def recordedInlet (t : Nat) : Nat :=
  [1,0,0,0,1,1,0,0,0,1,0,1].getD (t%period) 0

def window (t : Nat) : Nat → Row := fun i => cycle (t+i)

abbrev GapSupport := ElevenSixteenHighTailProductCycle.GapSupport
abbrev LocalChecks := ElevenSixteenHighTailProductCycle.LocalChecks
abbrev BaseCertificate := ElevenSixteenHighTailProductCycle.BaseCertificate
abbrev NoZero := ElevenSixteenHighTailProductCycle.NoZero
abbrev NoEleven := ElevenSixteenHighTailProductCycle.NoEleven
abbrev NinthChecks := ElevenSixteenHighTailProductCycle.NinthChecks
abbrev NoSixteen := ElevenSixteenHighTailProductCycle.NoSixteen
abbrev NoHighTail := ElevenSixteenHighTailProductCycle.NoHighTail

abbrev LinkedSupport := LinkedSixProductCycle.LinkedSupport
abbrev InheritedCertificate := LinkedSixProductCycle.Certificate

/-- Both exact eight-row exclusions, with phase only at the first row.
The LowTwo family restricts only inlet2; the free family has no inlet premise.
In particular the target-row inlet is free. -/
def NoEightWords (p : Phase) (W : Nat → Row) : Prop :=
  p.val%2=0 → ∀ c : Column, ∀ variant : Bool,
    ¬(∀ j : Fin 8,
      A W c j.val=FinitePhysicalEightWordMonitors.wordValue variant j.val ∧
      (variant=false ∧ j.val=2 → L W c j.val=0))

def Certificate (p : Phase) (W : Nat → Row) : Prop :=
  InheritedCertificate p W ∧ NoEightWords p W

/-- Exact cached order: v0,k0,...,v4,k4,v5,n0,j0,...,n4,j4. -/
def linkedWitnessData : List (List Nat) :=
  [[11,0,2,0,4,0,6,0,13,0,8,0,0,1,0,2,0,2,0,4,0],
   [11,0,4,0,8,0,12,0,5,0,14,2,0,2,0,4,0,4,0,9,0],
   [11,0,4,0,8,0,16,1,14,0,5,2,0,4,0,8,0,9,1,0,0],
   [4,0,6,0,13,0,9,1,0,0,0,2,0,2,1,5,0,9,1,0,0],
   [8,0,12,0,5,1,9,1,0,0,0,4,0,6,0,13,0,9,1,0,0],
   [8,0,16,1,14,0,10,1,2,0,2,8,0,12,0,5,0,9,1,0,0],
   [13,0,9,1,0,0,3,1,7,0,16,5,0,11,0,3,0,9,1,9,0],
   [5,0,9,1,0,0,0,0,0,0,0,4,0,9,1,0,0,0,0,0,0],
   [14,0,10,1,2,0,2,0,4,0,4,5,0,9,1,0,0,0,0,0,0],
   [0,0,3,1,7,0,9,1,9,0,9,3,0,11,0,2,0,9,1,9,0],
   [0,0,0,0,0,0,7,1,15,0,5,0,0,3,1,7,0,9,1,9,0],
   [2,0,2,0,4,0,4,0,9,1,9,0,0,0,0,0,0,4,1,9,1],
   [7,0,9,1,9,0,15,1,11,0,2,2,1,12,1,5,0,9,1,0,0],
   [0,0,7,1,15,0,5,1,11,0,1,7,0,9,1,9,0,9,1,9,0],
   [4,0,4,0,9,1,5,0,11,1,3,0,0,7,1,15,0,5,0,10,0],
   [9,0,15,1,11,0,2,0,4,0,4,5,0,9,1,0,0,0,0,0,0],
   [15,0,5,1,11,0,4,0,8,0,14,9,0,11,0,2,0,3,0,6,0],
   [9,1,5,0,11,1,4,0,8,0,10,15,0,5,1,11,0,1,0,2,0]]

def linkedWitnessRow (p : Index) (c : Column) : List Nat :=
  linkedWitnessData.getD ((p.val/2)*3+c.val) []
def linkedValue (p : Index) (c : Column) (i : Nat) : Nat :=
  (linkedWitnessRow p c).getD i 0

/-- Closed checks at supplied values; no existential decision procedure. -/
def LinkedWitnessFacts (p : Index) (c : Column) : Prop :=
  let W := window p.val
  let a := A W c
  let l := L W c
  let h := H (phase6 p.val) W c
  let w := linkedValue p c
  SharedPredecessorSixLinked.WitnessBounds
    (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    (w 6) (w 7) (w 8) (w 9) (w 10)
    (w 11) (w 12) (w 13) (w 14) (w 15)
    (w 16) (w 17) (w 18) (w 19) (w 20) ∧
  SharedPredecessorSixLinked.WitnessBody
    (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
    (l 0) (l 1) (l 2) (l 3) (l 4)
    (h 0) (h 1) (h 2) (h 3) (h 4)
    (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    (w 6) (w 7) (w 8) (w 9) (w 10)
    (w 11) (w 12) (w 13) (w 14) (w 15)
    (w 16) (w 17) (w 18) (w 19) (w 20)

instance (p : Index) (c : Column) : Decidable (LinkedWitnessFacts p c) := by
  dsimp only [LinkedWitnessFacts,SharedPredecessorSixLinked.WitnessBounds,
    SharedPredecessorSixWithGap.WitnessBounds]
  infer_instance

private theorem literal_local_checks (p : Index) :
    LocalChecks (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index, LocalChecks (phase6 q.val) (window q.val) := by
    decide +kernel
  exact checks p

private theorem literal_linked_witness_facts (p : Index) (c : Column)
    (he : p.val%2=0) : LinkedWitnessFacts p c := by
  have checks : ∀ q : Index, ∀ d : Column,
      q.val%2=0 → LinkedWitnessFacts q d := by
    decide +kernel
  exact checks p c he

private theorem literal_linked_support (p : Index) (c : Column)
    (he : p.val%2=0) : LinkedSupport (phase6 p.val) (window p.val) c := by
  have hf := literal_linked_witness_facts p c he
  dsimp only [LinkedWitnessFacts] at hf
  rcases hf with ⟨hb,hbody⟩
  rcases hb with ⟨hv,hv5,hn⟩
  rcases hv with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4⟩
  rcases hn with ⟨hn0,hj0,hn1,hj1,hn2,hj2,hn3,hj3,hn4,hj4⟩
  exact ⟨linkedValue p c 0,hv0,linkedValue p c 1,hk0,
    linkedValue p c 2,hv1,linkedValue p c 3,hk1,
    linkedValue p c 4,hv2,linkedValue p c 5,hk2,
    linkedValue p c 6,hv3,linkedValue p c 7,hk3,
    linkedValue p c 8,hv4,linkedValue p c 9,hk4,
    linkedValue p c 10,hv5,
    linkedValue p c 11,hn0,linkedValue p c 12,hj0,
    linkedValue p c 13,hn1,linkedValue p c 14,hj1,
    linkedValue p c 15,hn2,linkedValue p c 16,hj2,
    linkedValue p c 17,hn3,linkedValue p c 18,hj3,
    linkedValue p c 19,hn4,linkedValue p c 20,hj4,hbody⟩

/-- The same linked witness supplies the older outer body and gap guard. -/
private theorem literal_gap_support (p : Index) (c : Column)
    (he : p.val%2=0) : GapSupport (phase6 p.val) (window p.val) c := by
  exact SharedPredecessorSixLinked.supported_implies_outer
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (literal_linked_support p c he)

private theorem literal_six_support (p : Index) (c : Column)
    (he : p.val%2=0) : SixSupport (phase6 p.val) (window p.val) c := by
  exact SharedPredecessorSixWithGap.supported_implies_old
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (literal_gap_support p c he)

/-- The older four-row support uses the first three states of this same
saved six-row witness; no older support solver is repeated. -/
private theorem literal_four_support (p : Index) (c : Column)
    (he : p.val%2=0) : FourSupport (phase6 p.val) (window p.val) c := by
  have hs := literal_six_support p c he
  rcases hs with ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
    _v3,_hv3,_k3,_hk3,_v4,_hv4,_k4,_hk4,hrest⟩
  rcases hrest with ⟨hl0,hl1,hl2,_hl3,_hl4,he0,he2,_he4,hi0,hi1,ho1,_rest⟩
  exact ⟨⟨v0,hv0⟩,⟨k0,hk0⟩,⟨v1,hv1⟩,⟨k1,hk1⟩,
    ⟨v2,hv2⟩,⟨k2,hk2⟩,hl0,hl1,hl2,he0,he2,hi0,hi1,ho1⟩

private theorem literal_recorded_inlets (p : Index) :
    lowWCarry (cycle p.val)=recordedInlet p.val := by
  have checks : ∀ q : Index, lowWCarry (cycle q.val)=recordedInlet q.val := by
    decide +kernel
  exact checks p

private theorem phase6_parity (t : Nat) : (phase6 t).val%2=t%2 := by
  change (t%6)%2=t%2
  exact Nat.mod_mod_of_dvd t (by decide : 2∣6)

/-- Every start, column, inherited predicate, and closing wrap. -/
private theorem literal_gap_certificate (p : Index) :
    TripleZeroProductCycle.BaseCertificate (phase6 p.val) (window p.val) := by
  have hold : TwelveHiddenProductCycle.Certificate (phase6 p.val) (window p.val) := by
    refine ⟨⟨⟨(literal_local_checks p).1.1.1,?_⟩,?_⟩,?_⟩
    · intro he c
      rw [phase6_parity] at he
      exact ⟨literal_four_support p c he,literal_six_support p c he⟩
    · intro he c
      exact (literal_local_checks p).1.1.2 c he
    · intro he c
      exact (literal_local_checks p).1.2 c he
  refine ⟨hold,?_⟩
  intro he c
  have hp : p.val%2=0 := by simpa only [phase6_parity] using he
  exact ⟨literal_gap_support p c hp,(literal_local_checks p).2 c he⟩

private theorem literal_base_certificate (p : Index) :
    BaseCertificate (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index, NoZero (phase6 q.val) (window q.val) := by
    decide +kernel
  exact ⟨literal_gap_certificate p,checks p⟩

private theorem literal_old_certificate (p : Index) :
    ElevenSixteenHighTailProductCycle.Certificate (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index,
      NoEleven (phase6 q.val) (window q.val) ∧
      NinthChecks (phase6 q.val) (window q.val) ∧
      NoSixteen (phase6 q.val) (window q.val) ∧
      NoHighTail (phase6 q.val) (window q.val) := by
    decide +kernel
  exact ⟨⟨⟨literal_base_certificate p,(checks p).1,(checks p).2.1⟩,
      (checks p).2.2.1⟩,(checks p).2.2.2⟩

private theorem literal_inherited_certificate (p : Index) :
    InheritedCertificate (phase6 p.val) (window p.val) := by
  refine ⟨literal_old_certificate p,?_⟩
  intro he c
  have hp : p.val%2=0 := by
    simpa only [phase6_parity] using he
  exact literal_linked_support p c hp

open FiniteFourteenStateEightWordMonitor
  (PackedState Observation packedDelta packedDecode packedMonitorOK
   familyPredicate familyIndex)

/-- The proper-prefix scan from empty is contained in ANY state stream
that follows the exact decoder transition. No seed equality is assumed. -/
private theorem scan_subset_decoded (xs : Nat → Observation)
    (states : Nat → PackedState)
    (hstep : ∀ t, packedDelta (states t) (xs t)=states (t+1))
    (i : Fin 6) (t : Nat) :
    ∀ k, FinitePrefixMonitor.scan 8 (familyPredicate i) xs t k →
      packedDecode (states t) i k := by
  induction t with
  | zero =>
    intro k hk
    exact False.elim hk
  | succ t ih =>
    intro k hk
    rw [←hstep t,FiniteFourteenStateEightWordMonitor.packed_decode_step]
    rcases hk with ⟨hk0,hk8,hlast,hprev⟩
    refine ⟨hk0,hk8,hlast,?_⟩
    rcases hprev with hunit | hold
    · exact Or.inl hunit
    · exact Or.inr (ih (k-1) hold)

/-- Permitted transitions from an arbitrary saved initial state exclude
every complete actual eight-token word, including words crossing a seam. -/
theorem packed_path_excludes_word (xs : Nat → Observation)
    (states : Nat → PackedState)
    (hstep : ∀ t, packedDelta (states t) (xs t)=states (t+1))
    (hOK : ∀ t, packedMonitorOK (states t) (xs t))
    (i : Fin 6) (s : Nat) :
    ¬FinitePrefixMonitor.Matches 8 (familyPredicate i) xs s := by
  intro hmatch
  have hh :=
    (FinitePrefixMonitor.hit_scan_iff_occurrence 8 (familyPredicate i)
      xs (by decide) (s+7)).2 ⟨s,by omega,hmatch⟩
  have hprefix := scan_subset_decoded xs states hstep i (s+7) 7 hh.1
  exact (FiniteFourteenStateEightWordMonitor.packed_monitorOK_iff
    (states (s+7)) (xs (s+7))).1 (hOK (s+7)) i ⟨hprefix,hh.2⟩

/-- Saved ID tables are literal provenance. Only the original base-code
identity below is asserted as a theorem; full product membership is separate. -/
def originalID (t : Nat) : Nat := [8383,16766,33532,50458,59043,75489,80,13802,27604,46385,66054,72421].getD (t%period) 0
def savedProductID (t : Nat) : Nat := [1178,1961,2443,2591,576,813,1420,2069,2235,2738,2,2929].getD (t%period) 0
def savedParentID (t : Nat) : Nat := [1178,1961,2443,2591,576,813,1420,2069,2235,2738,2,2929].getD (t%period) 0
def savedAfterCode (t : Nat) : Nat := [211,0,0,0,0,0,0,0,0,0,0,0].getD (t%period) 0

/-- The incoming state at row i is the saved outgoing state of row i-1.
The extractor supplies this cyclic shift from the SAME returned rows. -/
def monitorState (t : Nat) : PackedState :=
  [⟨0,by decide⟩,⟨211,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩].getD (t%period)
    FiniteFourteenStateEightWordMonitor.packedReset

/-- Total bounded readout. The exact, untruncated ports are separately
proved in RowBindings, so modular constructors do not weaken the claim. -/
def rowObservation (p : Phase) (r : Row) : Observation :=
  ⟨p,
    fun c => ⟨IntervalProductTwelveCycle.value r c%19,
      Nat.mod_lt _ (by decide)⟩,
    fun c => ⟨IntervalProductTwelveCycle.low r c%2,
      Nat.mod_lt _ (by decide)⟩⟩

def observation (t : Nat) : Observation :=
  rowObservation (phase6 t) (cycle t)

def RowBindings (t : Nat) : Prop :=
  originalID t=StationaryGraphCertificate.encode (phase6 t)
      (StationaryTripleProjection.project (cycle t)) ∧
  (monitorState (t+1)).val=savedAfterCode t ∧
  ∀ c : Column,
    ((observation t).value c).val=A (window t) c 0 ∧
    ((observation t).low c).val=L (window t) c 0

instance (t : Nat) : Decidable (RowBindings t) := by
  unfold RowBindings
  infer_instance

def MonitorChecks (t : Nat) : Prop :=
  packedDelta (monitorState t) (observation t)=monitorState (t+1) ∧
  packedMonitorOK (monitorState t) (observation t)

instance (t : Nat) : Decidable (MonitorChecks t) := by
  unfold MonitorChecks FiniteFourteenStateEightWordMonitor.packedMonitorOK
    FiniteFourteenStateEightWordMonitor.monitorOK
  infer_instance

private theorem literal_row_bindings (p : Index) : RowBindings p.val := by
  have checks : ∀ q : Index, RowBindings q.val := by
    decide +kernel
  exact checks p

private theorem literal_monitor_checks (p : Index) : MonitorChecks p.val := by
  have checks : ∀ q : Index, MonitorChecks q.val := by
    decide +kernel
  exact checks p

private theorem cycle_mod_add (t i : Nat) :
    cycle (t%period+i)=cycle (t+i) := by
  simp only [cycle,Nat.add_mod,Nat.mod_mod]

private theorem cycle_mod (t : Nat) : cycle (t%period)=cycle t := by
  simp only [cycle,Nat.mod_mod]

private theorem window_mod (t : Nat) : window (t%period)=window t := by
  funext i
  exact cycle_mod_add t i

private theorem phase6_mod (t : Nat) : phase6 (t%period)=phase6 t := by
  apply Fin.eq_of_val_eq
  exact Nat.mod_mod_of_dvd t (by decide : 6∣period)

private theorem state_mod_add (t i : Nat) :
    monitorState (t%period+i)=monitorState (t+i) := by
  simp only [monitorState,Nat.add_mod,Nat.mod_mod]

private theorem state_mod (t : Nat) :
    monitorState (t%period)=monitorState t := by
  simp only [monitorState,Nat.mod_mod]

private theorem observation_mod (t : Nat) :
    observation (t%period)=observation t := by
  unfold observation
  rw [phase6_mod,cycle_mod]

private theorem originalID_mod (t : Nat) : originalID (t%period)=originalID t := by
  simp only [originalID,Nat.mod_mod]

private theorem afterCode_mod (t : Nat) :
    savedAfterCode (t%period)=savedAfterCode t := by
  simp only [savedAfterCode,Nat.mod_mod]

theorem infinite_recorded_inlets (t : Nat) :
    lowWCarry (cycle t)=recordedInlet t := by
  have hf := literal_recorded_inlets ⟨t%period,Nat.mod_lt _ (by decide)⟩
  simpa only [cycle,recordedInlet,Nat.mod_mod] using hf

theorem infinite_row_bindings (t : Nat) : RowBindings t := by
  have hf := literal_row_bindings ⟨t%period,Nat.mod_lt _ (by decide)⟩
  change RowBindings (t%period) at hf
  simpa only [RowBindings,originalID_mod,phase6_mod,cycle_mod,state_mod_add,
    afterCode_mod,observation_mod,window_mod] using hf

theorem infinite_monitor_steps (t : Nat) : MonitorChecks t := by
  have hf := literal_monitor_checks ⟨t%period,Nat.mod_lt _ (by decide)⟩
  change MonitorChecks (t%period) at hf
  simpa only [MonitorChecks,state_mod,state_mod_add,observation_mod] using hf

private theorem infinite_inherited_certificate (t : Nat) :
    InheritedCertificate (phase6 t) (window t) := by
  have hf := literal_inherited_certificate ⟨t%period,Nat.mod_lt _ (by decide)⟩
  change InheritedCertificate (phase6 (t%period)) (window (t%period)) at hf
  simpa only [phase6_mod,window_mod] using hf

/-- The exact coefficient/inlet exclusions follow from the monitor proof,
not from an independent existential search or a reset on each window. -/
private theorem infinite_no_eight_words (t : Nat) :
    NoEightWords (phase6 t) (window t) := by
  intro he c variant hword
  have hmatch : FinitePrefixMonitor.Matches 8
      (familyPredicate (familyIndex variant c)) observation t := by
    intro j hj
    have hw := hword ⟨j,hj⟩
    have hr := (infinite_row_bindings (t+j)).2.2 c
    unfold familyPredicate
    rw [FiniteFourteenStateEightWordMonitor.family_variant_index,
      FiniteFourteenStateEightWordMonitor.family_column_index]
    change ((observation (t+j)).value c).val=
        FinitePhysicalEightWordMonitors.wordValue variant j ∧
      (j=0 → (observation (t+j)).phase.val%2=0) ∧
      (variant=false ∧ j=2 → ((observation (t+j)).low c).val=0)
    refine ⟨?_,?_,?_⟩
    · have hs : A (window (t+j)) c 0=A (window t) c j := by rfl
      exact hr.1.trans (hs.trans hw.1)
    · intro hj0
      subst j
      simpa only [observation,rowObservation,Nat.add_zero] using he
    · intro hl
      have hs : L (window (t+j)) c 0=L (window t) c j := by rfl
      exact hr.2.trans (hs.trans (hw.2 hl))
  exact packed_path_excludes_word observation monitorState
    (fun u => (infinite_monitor_steps u).1)
    (fun u => (infinite_monitor_steps u).2)
    (familyIndex variant c) t hmatch

theorem literal_certificate (p : Index) :
    Certificate (phase6 p.val) (window p.val) :=
  ⟨literal_inherited_certificate p,infinite_no_eight_words p.val⟩

theorem infinite_certificate (t : Nat) :
    Certificate (phase6 t) (fun i => cycle (t+i)) :=
  ⟨infinite_inherited_certificate t,infinite_no_eight_words t⟩

theorem cycle_periodic (t : Nat) : cycle (t+period)=cycle t := by
  simp only [cycle,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem monitor_periodic (t : Nat) :
    monitorState (t+period)=monitorState t := by
  simp only [monitorState,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

abbrev nonreferenceOffset : Nat := 0

theorem recurrent_nonreference (k : Nat) :
    (cycle (period*k+nonreferenceOffset)).x≠
      uniform (period*k+nonreferenceOffset) := by
  have hm : (period*k+nonreferenceOffset)%period=nonreferenceOffset := by
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,
      Nat.zero_mod,Nat.zero_add,
      show nonreferenceOffset%period=nonreferenceOffset by decide]
  have hu : (period*k+nonreferenceOffset)%6=nonreferenceOffset%6 := by
    simp only [Nat.add_mod,Nat.mul_mod,show period%6=0 by decide,
      Nat.zero_mul,Nat.zero_mod,Nat.zero_add]
  have h0 : (cycle nonreferenceOffset).x≠uniform nonreferenceOffset := by
    decide +kernel
  simpa only [cycle,uniform,hm,hu,
    show nonreferenceOffset%period=nonreferenceOffset by decide] using h0

/-- One recurrent abstract row stream and its exact packed monitor stream.
The row-v/inlet and Linked witnesses remain local to their own edges/windows;
neither becomes an actual globally coherent hidden physical column. -/
theorem recurrent_relaxation_witness :
    ∃ W : Nat → Row, ∃ q : Nat → PackedState,
      (∀ t, Certificate (phase6 t) (fun i => W (t+i))) ∧
      (∀ t, packedDelta (q t) (rowObservation (phase6 t) (W t))=q (t+1) ∧
        packedMonitorOK (q t) (rowObservation (phase6 t) (W t))) ∧
      (∀ t, W (t+period)=W t) ∧
      (∀ t, q (t+period)=q t) ∧
      (∀ t, lowWCarry (W t)=recordedInlet t) ∧
      (∀ t, originalID t=StationaryGraphCertificate.encode (phase6 t)
        (StationaryTripleProjection.project (W t))) ∧
      ∀ k, (W (period*k+nonreferenceOffset)).x≠
        uniform (period*k+nonreferenceOffset) :=
  ⟨cycle,monitorState,infinite_certificate,infinite_monitor_steps,
    cycle_periodic,monitor_periodic,infinite_recorded_inlets,
    fun t => (infinite_row_bindings t).1,recurrent_nonreference⟩

#print axioms packed_path_excludes_word
#print axioms literal_certificate
#print axioms infinite_certificate
#print axioms infinite_recorded_inlets
#print axioms infinite_row_bindings
#print axioms infinite_monitor_steps
#print axioms cycle_periodic
#print axioms recurrent_nonreference
#print axioms recurrent_relaxation_witness

end UniformSixRelaxationProbe.TwoEightWordsProductCycle
