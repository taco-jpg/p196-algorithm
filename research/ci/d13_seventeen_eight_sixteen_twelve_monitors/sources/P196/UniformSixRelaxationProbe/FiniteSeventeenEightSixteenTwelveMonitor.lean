import P196.UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor
import P196.UniformSixRelaxationProbe.FiniteThreeColumnCodec

/-! Exact proper-prefix monitoring for the twelve-row word
17,8,17,8,17,16,14,9,0,0,0,8.

State0 is empty. A positive state q contains prefix length q; states3 and5
also contain length1. State4 has no length2: source inlet1 is1, whereas
source inlet3 is0. Every offset retains its parity, source inlets0..10 are
fixed, and the terminal inlet11 is free.

Local identities quantify over every encoded state and token. Accepted
prefix-scan and three-column packing theorems supply the compositional
results. No physical occurrence, saved parent membership or closed path
is assumed or constructed here. -/
namespace UniformSixRelaxationProbe.FiniteSeventeenEightSixteenTwelveMonitor
open FiniteFourteenStateEightWordMonitor (Token Column Observation tokenAt)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev State := Fin 12
abbrev PackedState := FiniteThreeColumnCodec.PackedState 12

def wordValue : Nat → Nat
  | 0 => 17
  | 1 => 8
  | 2 => 17
  | 3 => 8
  | 4 => 17
  | 5 => 16
  | 6 => 14
  | 7 => 9
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 8
  | _ => 0

def lowValue : Nat → Nat
  | 1 => 1
  | 5 => 1
  | 7 => 1
  | _ => 0

def predicate (j : Nat) (x : Token) : Prop :=
  x.value.val=wordValue j ∧ x.phase.val%2=j%2 ∧
    (j<11 → x.low.val=lowValue j)

instance (j : Nat) (x : Token) : Decidable (predicate j x) := by
  unfold predicate
  infer_instance

def decode (q : State) (k : Nat) : Prop :=
  0<k ∧ k<12 ∧
    (k=q.val ∨ ((q.val=3 ∨ q.val=5) ∧ k=1))

instance (q : State) (k : Nat) : Decidable (decode q k) := by
  unfold decode
  infer_instance

def reset : State := ⟨0,by decide⟩

def head (x : Token) : State :=
  if predicate 0 x then ⟨1,by decide⟩ else reset

def delta (q : State) (x : Token) : State :=
  if q.val=3 then
    if predicate 3 x then ⟨4,by decide⟩
    else if predicate 1 x then ⟨2,by decide⟩ else head x
  else if q.val=5 then
    if predicate 5 x then ⟨6,by decide⟩
    else if predicate 1 x then ⟨2,by decide⟩ else head x
  else if hq : 0<q.val ∧ q.val<11 then
    if predicate q.val x then ⟨q.val+1,by omega⟩ else head x
  else head x

def hitCode (q : State) (x : Token) : Bool :=
  decide (q.val=11 ∧ predicate 11 x)

def monitorOK (q : State) (x : Token) : Prop := hitCode q x=false

private def LocalIdentities (q : State) (x : Token) : Prop :=
  (∀ k : Fin 12,
    decode (delta q x) k.val ↔
      FinitePrefixMonitor.step 12 predicate (decode q) x k.val) ∧
  (monitorOK q x ↔
    ¬FinitePrefixMonitor.hit 12 predicate (decode q) x)

private instance (q : State) (x : Token) :
    Decidable (LocalIdentities q x) := by
  unfold LocalIdentities FinitePrefixMonitor.step
    FinitePrefixMonitor.hit monitorOK
  infer_instance

private theorem local_identities (q : State) (x : Token) :
    LocalIdentities q x := by
  have checked : ∀ q' : State, ∀ v : Fin 19, ∀ l : Fin 2, ∀ p : Fin 6,
      LocalIdentities q' ⟨v,l,p⟩ := by
    decide +kernel
  exact checked q x.value x.low x.phase

theorem decode_reset : decode reset=FinitePrefixMonitor.empty := by
  funext k
  apply propext
  simp [decode,reset,FinitePrefixMonitor.empty] <;> omega

theorem decode_step (q : State) (x : Token) :
    decode (delta q x)=
      FinitePrefixMonitor.step 12 predicate (decode q) x := by
  funext k
  apply propext
  by_cases hk : k<12
  · exact (local_identities q x).1 ⟨k,hk⟩
  · simp [decode,FinitePrefixMonitor.step,hk]

theorem monitorOK_iff (q : State) (x : Token) :
    monitorOK q x ↔
      ¬FinitePrefixMonitor.hit 12 predicate (decode q) x :=
  (local_identities q x).2

theorem overlap_three_decode (k : Nat) :
    decode ⟨3,by decide⟩ k ↔ k=1 ∨ k=3 := by
  dsimp [decode]
  omega

theorem overlap_five_decode (k : Nat) :
    decode ⟨5,by decide⟩ k ↔ k=1 ∨ k=5 := by
  dsimp [decode]
  omega

theorem scan_decode_active (xs : Nat → Token) (t : Nat) :
    decode (FinitePrefixMonitor.encodedScan delta reset xs t)=
      FinitePrefixMonitor.Active 12 predicate xs t := by
  exact FinitePrefixMonitor.encoded_scan_active 12 predicate
    delta reset decode xs decode_reset decode_step t

theorem scan_noWord_admissible (xs : Nat → Token) (n : Nat)
    (hNo : FinitePrefixMonitor.NoWord 12 predicate xs n) :
    ∀ t, t<n →
      monitorOK (FinitePrefixMonitor.encodedScan delta reset xs t) (xs t) := by
  exact FinitePrefixMonitor.encoded_monitorOK 12 predicate
    delta reset decode monitorOK xs n (by decide : 2≤(12 : Nat))
    decode_reset decode_step monitorOK_iff hNo

def pack (f : Column → State) : PackedState :=
  FiniteThreeColumnCodec.pack f

def digit (q : PackedState) (d : Column) : State :=
  FiniteThreeColumnCodec.digit (by decide : 0<(12 : Nat)) q d

theorem digit_pack (f : Column → State) (d : Column) :
    digit (pack f) d=f d := by
  exact FiniteThreeColumnCodec.digit_pack (by decide : 0<(12 : Nat)) f d

theorem pack_digit (q : PackedState) : pack (digit q)=q := by
  exact FiniteThreeColumnCodec.pack_digit (by decide : 0<(12 : Nat)) q

def packedReset : PackedState := pack (fun _ => reset)

theorem packed_reset_zero : packedReset.val=0 := by rfl

def packedDelta (q : PackedState) (x : Observation) : PackedState :=
  pack (fun d => delta (digit q d) (tokenAt x d))

def familyPredicate (d : Column) (j : Nat) (x : Observation) : Prop :=
  predicate j (tokenAt x d)

def packedDecode (q : PackedState) (d : Column) (k : Nat) : Prop :=
  decode (digit q d) k

def packedMonitorOK (q : PackedState) (x : Observation) : Prop :=
  ∀ d : Column, monitorOK (digit q d) (tokenAt x d)

theorem packed_decode_reset (d : Column) :
    packedDecode packedReset d=FinitePrefixMonitor.empty := by
  unfold packedDecode packedReset
  rw [digit_pack]
  exact decode_reset

theorem packed_decode_step (q : PackedState) (x : Observation) (d : Column) :
    packedDecode (packedDelta q x) d=
      FinitePrefixMonitor.step 12 (familyPredicate d) (packedDecode q d) x := by
  unfold packedDecode packedDelta
  rw [digit_pack]
  exact decode_step (digit q d) (tokenAt x d)

theorem packed_monitorOK_iff (q : PackedState) (x : Observation) :
    packedMonitorOK q x ↔ ∀ d : Column,
      ¬FinitePrefixMonitor.hit 12 (familyPredicate d) (packedDecode q d) x := by
  constructor
  · intro h d
    exact (monitorOK_iff (digit q d) (tokenAt x d)).1 (h d)
  · intro h d
    exact (monitorOK_iff (digit q d) (tokenAt x d)).2 (h d)

theorem packed_scan_noWord_admissible (xs : Nat → Observation) (n : Nat)
    (hNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 12 (familyPredicate d) xs n) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset xs t) (xs t) := by
  exact FinitePrefixMonitor.encoded_family_monitorOK
    (fun _ : Column => 12) familyPredicate
    packedDelta packedReset packedDecode packedMonitorOK xs n
    (fun _ => (by decide : 2≤(12 : Nat)))
    packed_decode_reset packed_decode_step packed_monitorOK_iff hNo

#print axioms decode_reset
#print axioms decode_step
#print axioms monitorOK_iff
#print axioms overlap_three_decode
#print axioms overlap_five_decode
#print axioms scan_decode_active
#print axioms scan_noWord_admissible
#print axioms digit_pack
#print axioms pack_digit
#print axioms packed_reset_zero
#print axioms packed_decode_reset
#print axioms packed_decode_step
#print axioms packed_monitorOK_iff
#print axioms packed_scan_noWord_admissible

end UniformSixRelaxationProbe.FiniteSeventeenEightSixteenTwelveMonitor
