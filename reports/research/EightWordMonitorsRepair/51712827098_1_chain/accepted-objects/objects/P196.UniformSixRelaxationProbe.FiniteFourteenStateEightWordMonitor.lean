import P196.UniformSixRelaxationProbe.FinitePhysicalEightWordMonitors

/-! The exact fourteen-state monitor for the two eight-word exclusions.
State0 is empty, state1 contains both length-one prefixes, states2..7 are
LowTwo lengths2..7, and states8..13 are free-inlet lengths2..7. The two
words contain coefficient11 only at their first position. All local
decoder identities are checked over the finite valid token domain;
the generic prefix theorem then retains every overlapping prefix.

The three-column code is q0+14*q1+196*q2. The family index is
3*variant+column. Rejection is separate from the total next-state map.
This is a finite monitor implementation and physical necessity bridge.
No retained-table entry, graph closure, inherited-monitor identity,
or physical realization converse is asserted. -/
namespace UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure Token where
  value : Fin 19
  low : Fin 2
  phase : Fin 6

abbrev State := Fin 14

def predicate (variant : Bool) (j : Nat) (x : Token) : Prop :=
  x.value.val=FinitePhysicalEightWordMonitors.wordValue variant j ∧
    (j=0 → x.phase.val%2=0) ∧
    (variant=false ∧ j=2 → x.low.val=0)

instance (variant : Bool) (j : Nat) (x : Token) :
    Decidable (predicate variant j x) := by
  unfold predicate
  infer_instance

/-- Every proper prefix encoded by one of the fourteen states. -/
def decode (q : State) (variant : Bool) (k : Nat) : Prop :=
  0<k ∧ k<8 ∧
    ((q.val=1 ∧ k=1) ∨
     (variant=false ∧ 2≤q.val ∧ q.val≤7 ∧ k=q.val) ∨
     (variant=true ∧ 8≤q.val ∧ q.val≤13 ∧ k=q.val-6))

instance (q : State) (variant : Bool) (k : Nat) :
    Decidable (decode q variant k) := by
  unfold decode
  infer_instance

def reset : State := ⟨0,by decide⟩

/-- The normalized form of the frozen JavaScript next-state rule.
A fresh even11 cannot simultaneously extend a nonempty old prefix. -/
def delta (q : State) (x : Token) : State :=
  if predicate false 0 x then ⟨1,by decide⟩
  else if q.val=1 then
    if predicate false 1 x then ⟨2,by decide⟩
    else if predicate true 1 x then ⟨8,by decide⟩
    else reset
  else if hlo : 2≤q.val ∧ q.val<7 then
    if predicate false q.val x then ⟨q.val+1,by omega⟩ else reset
  else if hhi : 8≤q.val ∧ q.val<13 then
    if predicate true (q.val-6) x then ⟨q.val+1,by omega⟩ else reset
  else reset

/-- Bit0 is the LowTwo hit and bit1 the free-inlet hit. -/
def hitCode (q : State) (x : Token) : Nat :=
  if q.val=7 ∧ predicate false 7 x then 1
  else if q.val=13 ∧ predicate true 7 x then 2
  else 0

def hitBit (q : State) (x : Token) (variant : Bool) : Prop :=
  (hitCode q x / (if variant then 2 else 1))%2=1

instance (q : State) (x : Token) (variant : Bool) :
    Decidable (hitBit q x variant) := by
  unfold hitBit
  infer_instance

def monitorOK (q : State) (x : Token) : Prop := hitCode q x=0

/-- Only finite supplied state/token domains occur in this closed check.
No graph, temporal path, hidden witness, or existential support is searched. -/
private def LocalIdentities (q : State) (x : Token) : Prop :=
  (∀ k : Fin 8,
    (decode (delta q x) false k.val ↔
      FinitePrefixMonitor.step 8 (predicate false) (decode q false) x k.val) ∧
    (decode (delta q x) true k.val ↔
      FinitePrefixMonitor.step 8 (predicate true) (decode q true) x k.val)) ∧
  (hitBit q x false ↔
    FinitePrefixMonitor.hit 8 (predicate false) (decode q false) x) ∧
  (hitBit q x true ↔
    FinitePrefixMonitor.hit 8 (predicate true) (decode q true) x) ∧
  (monitorOK q x ↔
    (¬FinitePrefixMonitor.hit 8 (predicate false) (decode q false) x) ∧
    (¬FinitePrefixMonitor.hit 8 (predicate true) (decode q true) x))

private instance (q : State) (x : Token) : Decidable (LocalIdentities q x) := by
  unfold LocalIdentities FinitePrefixMonitor.step FinitePrefixMonitor.hit monitorOK
  infer_instance

private theorem local_identities (q : State) (x : Token) :
    LocalIdentities q x := by
  have checked : ∀ q' : State, ∀ v : Fin 19, ∀ l : Fin 2, ∀ p : Fin 6,
      LocalIdentities q' ⟨v,l,p⟩ := by
    decide +kernel
  exact checked q x.value x.low x.phase

theorem decode_reset (variant : Bool) :
    decode reset variant=FinitePrefixMonitor.empty := by
  funext k
  apply propext
  simp [decode,reset,FinitePrefixMonitor.empty]

/-- Equality at every Nat prefix length, including invalid lengths. -/
theorem decode_step (q : State) (x : Token) (variant : Bool) :
    decode (delta q x) variant=
      FinitePrefixMonitor.step 8 (predicate variant) (decode q variant) x := by
  funext k
  apply propext
  by_cases hk : k<8
  · have h := (local_identities q x).1 ⟨k,hk⟩
    cases variant with
    | false => exact h.1
    | true => exact h.2
  · simp [decode,FinitePrefixMonitor.step,hk]

theorem hit_bit_iff (q : State) (x : Token) (variant : Bool) :
    hitBit q x variant ↔
      FinitePrefixMonitor.hit 8 (predicate variant) (decode q variant) x := by
  cases variant with
  | false => exact (local_identities q x).2.1
  | true => exact (local_identities q x).2.2.1

theorem monitorOK_iff (q : State) (x : Token) :
    monitorOK q x ↔ ∀ variant : Bool,
      ¬FinitePrefixMonitor.hit 8 (predicate variant) (decode q variant) x := by
  constructor
  · intro h variant
    have hh := (local_identities q x).2.2.2.1 h
    cases variant with
    | false => exact hh.1
    | true => exact hh.2
  · intro h
    exact (local_identities q x).2.2.2.2 ⟨h false,h true⟩

/-- The concrete scan has all-prefix semantics, not a longest-prefix premise. -/
theorem scan_decode_active (xs : Nat → Token) (t : Nat) (variant : Bool) :
    decode (FinitePrefixMonitor.encodedScan delta reset xs t) variant=
      FinitePrefixMonitor.Active 8 (predicate variant) xs t := by
  exact FinitePrefixMonitor.encoded_scan_active 8 (predicate variant)
    delta reset (fun q => decode q variant) xs
    (decode_reset variant) (fun q x => decode_step q x variant) t

abbrev Column := Fin 3
abbrev PackedState := Fin 2744

structure Observation where
  phase : Fin 6
  value : Column → Fin 19
  low : Column → Fin 2

def tokenAt (x : Observation) (d : Column) : Token :=
  ⟨x.value d,x.low d,x.phase⟩

/-- The exact three-column integer code used by the frozen component. -/
def pack (f : Column → State) : PackedState :=
  ⟨(f 0).val+14*(f 1).val+196*(f 2).val,by
    have h0 := (f 0).isLt
    have h1 := (f 1).isLt
    have h2 := (f 2).isLt
    omega⟩

def digit (q : PackedState) (d : Column) : State :=
  if d.val=0 then ⟨q.val%14,Nat.mod_lt _ (by decide)⟩
  else if d.val=1 then ⟨(q.val/14)%14,Nat.mod_lt _ (by decide)⟩
  else ⟨q.val/196,by have hq := q.isLt; omega⟩

theorem digit_pack (f : Column → State) (d : Column) :
    digit (pack f) d=f d := by
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have hd : d.val=0 ∨ d.val=1 ∨ d.val=2 := by
    have h := d.isLt
    omega
  rcases hd with hd | hd | hd
  · have he : d=0 := Fin.eq_of_val_eq hd
    subst d
    apply Fin.eq_of_val_eq
    change ((f 0).val+14*(f 1).val+196*(f 2).val)%14=(f 0).val
    omega
  · have he : d=1 := Fin.eq_of_val_eq hd
    subst d
    apply Fin.eq_of_val_eq
    change (((f 0).val+14*(f 1).val+196*(f 2).val)/14)%14=(f 1).val
    omega
  · have he : d=2 := Fin.eq_of_val_eq hd
    subst d
    apply Fin.eq_of_val_eq
    change ((f 0).val+14*(f 1).val+196*(f 2).val)/196=(f 2).val
    omega

theorem pack_digit (q : PackedState) : pack (digit q)=q := by
  apply Fin.eq_of_val_eq
  change q.val%14+14*((q.val/14)%14)+196*(q.val/196)=q.val
  omega

def packedReset : PackedState := pack (fun _ => reset)

theorem packed_reset_zero : packedReset.val=0 := by rfl

def packedDelta (q : PackedState) (x : Observation) : PackedState :=
  pack (fun d => delta (digit q d) (tokenAt x d))

/-- False variants occupy family indices0..2; true variants3..5. -/
def familyVariant (i : Fin 6) : Bool := if i.val<3 then false else true

def familyColumn (i : Fin 6) : Column :=
  ⟨i.val%3,Nat.mod_lt _ (by decide)⟩

def familyIndex (variant : Bool) (d : Column) : Fin 6 :=
  ⟨(if variant then 3 else 0)+d.val,by
    have hd := d.isLt
    cases variant <;> dsimp <;> omega⟩

theorem family_variant_index (variant : Bool) (d : Column) :
    familyVariant (familyIndex variant d)=variant := by
  cases variant with
  | false =>
    simp [familyVariant,familyIndex,d.isLt]
  | true =>
    have hn : ¬(3+d.val<3) := by omega
    simp [familyVariant,familyIndex,hn]

theorem family_column_index (variant : Bool) (d : Column) :
    familyColumn (familyIndex variant d)=d := by
  apply Fin.eq_of_val_eq
  cases variant <;>
    simp [familyColumn,familyIndex,Nat.add_mod,Nat.mod_eq_of_lt d.isLt]

def familyPredicate (i : Fin 6) (j : Nat) (x : Observation) : Prop :=
  predicate (familyVariant i) j (tokenAt x (familyColumn i))

def packedDecode (q : PackedState) (i : Fin 6) (k : Nat) : Prop :=
  decode (digit q (familyColumn i)) (familyVariant i) k

def packedMonitorOK (q : PackedState) (x : Observation) : Prop :=
  ∀ d : Column, monitorOK (digit q d) (tokenAt x d)

/-- Exact equality with the physical bridge's token predicate. -/
theorem family_predicate_physical (i : Fin 6) (j : Nat) (x : Observation) :
    familyPredicate i j x=
      FinitePhysicalEightWordMonitors.token (familyVariant i) (familyColumn i)
        (fun y : Observation => y.phase.val)
        (fun y d => (y.value d).val) (fun y d => (y.low d).val) j x := by
  rfl

theorem packed_decode_reset (i : Fin 6) :
    packedDecode packedReset i=FinitePrefixMonitor.empty := by
  unfold packedDecode packedReset
  rw [digit_pack]
  exact decode_reset (familyVariant i)

theorem packed_decode_step (q : PackedState) (x : Observation) (i : Fin 6) :
    packedDecode (packedDelta q x) i=
      FinitePrefixMonitor.step 8 (familyPredicate i) (packedDecode q i) x := by
  unfold packedDecode packedDelta
  rw [digit_pack]
  exact decode_step (digit q (familyColumn i)) (tokenAt x (familyColumn i))
    (familyVariant i)

theorem packed_monitorOK_iff (q : PackedState) (x : Observation) :
    packedMonitorOK q x ↔ ∀ i : Fin 6,
      ¬FinitePrefixMonitor.hit 8 (familyPredicate i) (packedDecode q i) x := by
  constructor
  · intro h i
    have hh := (monitorOK_iff (digit q (familyColumn i))
      (tokenAt x (familyColumn i))).1 (h (familyColumn i))
    exact hh (familyVariant i)
  · intro h d
    apply (monitorOK_iff (digit q d) (tokenAt x d)).2
    intro variant
    have hh := h (familyIndex variant d)
    simpa only [packedDecode,familyPredicate,FinitePrefixMonitor.hit,
      family_variant_index,family_column_index] using hh

/-- The new concrete monitor family is admissible on the explicitly encoded
actual finite observations. Earlier monitors still require their own proof. -/
theorem fields_packed_monitorOK {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K n : Nat)
    (ht : s+n≤T) (hK : K+5<M)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=Fields.column E (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=Fields.inlet E (s+j) (K+d.val)) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset a t) (a t) := by
  exact FinitePhysicalEightWordMonitors.fields_family_monitorOK
    E h s K n ht hK ho a
    (fun x : Observation => x.phase.val)
    (fun x d => (x.value d).val) (fun x d => (x.low d).val)
    hphase hcolumn hinlet familyVariant familyColumn
    packedDelta packedReset packedDecode packedMonitorOK
    packed_decode_reset packed_decode_step packed_monitorOK_iff

theorem first228_packed_monitorOK
    (Q : Nat → List Nat) (hQ : First228 Q) (s K n : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ u, s≤u → u<s+n → origin u+4≤K)
    (a : Nat → Observation)
    (hphase : ∀ j, j<n → (a j).phase.val%2=(s+j)%2)
    (hcolumn : ∀ j, j<n → ∀ d : Column,
      ((a j).value d).val=Fields.column (edge228 Q) (s+j) (K+d.val))
    (hinlet : ∀ j, j<n → ∀ d : Column,
      ((a j).low d).val=Fields.inlet (edge228 Q) (s+j) (K+d.val)) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset a t) (a t) := by
  exact fields_packed_monitorOK (edge228 Q)
    (First228Fields.first228_column_laws Q hQ (s+n)) s K n
    (Nat.le_refl _) hK ho a hphase hcolumn hinlet

#print axioms decode_reset
#print axioms decode_step
#print axioms hit_bit_iff
#print axioms monitorOK_iff
#print axioms scan_decode_active
#print axioms digit_pack
#print axioms pack_digit
#print axioms packed_decode_reset
#print axioms packed_decode_step
#print axioms packed_monitorOK_iff
#print axioms fields_packed_monitorOK
#print axioms first228_packed_monitorOK

end UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor
