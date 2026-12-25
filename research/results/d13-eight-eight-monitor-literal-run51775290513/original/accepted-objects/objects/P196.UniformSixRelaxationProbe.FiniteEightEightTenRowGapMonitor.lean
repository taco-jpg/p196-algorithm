import P196.UniformSixRelaxationProbe.FiniteTenRowGapMonitor

/-! Exact all-overlap monitoring for [8,8,17,16,14,9,0,0,0,7].
The first nine low inlets are [0,0,0,1,0,1,0,0,0]; inlet9 is free.
Only offset0 requires even phase. States1..9 encode one proper prefix,
state10 encodes simultaneous prefixes {1,2}, and states0,11..13 encode
the empty set. The extra overlap state retains successive eligible8 tokens.

The accepted Fin14 carrier, Fin2744 packing and generic scan proofs are
reused. Rejection reads the incoming token before the state update.
The arbitrary-initial-state path theorem preserves cyclic seams.
No physical realization, graph coverage, hidden period or search is asserted. -/
namespace UniformSixRelaxationProbe.FiniteEightEightTenRowGapMonitor

open FiniteFourteenStateEightWordMonitor
  (Token State Column PackedState Observation pack digit tokenAt)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def wordValue : Nat → Nat
  | 0 => 8
  | 1 => 8
  | 2 => 17
  | 3 => 16
  | 4 => 14
  | 5 => 9
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 7
  | _ => 0

def lowValue : Nat → Nat
  | 3 => 1
  | 5 => 1
  | _ => 0

def predicate (j : Nat) (x : Token) : Prop :=
  x.value.val=wordValue j ∧
    (j=0 → x.phase.val%2=0) ∧
    (j<9 → x.low.val=lowValue j)

instance (j : Nat) (x : Token) : Decidable (predicate j x) := by
  unfold predicate
  infer_instance

def decode (q : State) (k : Nat) : Prop :=
  0<k ∧ k<10 ∧ (k=q.val ∨ (q.val=10 ∧ (k=1 ∨ k=2)))

instance (q : State) (k : Nat) : Decidable (decode q k) := by
  unfold decode
  infer_instance

def reset : State := ⟨0,by decide⟩

def delta (q : State) (x : Token) : State :=
  if predicate 0 x then
    if q.val=1 ∨ q.val=10 then ⟨10,by decide⟩ else ⟨1,by decide⟩
  else if q.val=10 then
    if predicate 1 x then ⟨2,by decide⟩
    else if predicate 2 x then ⟨3,by decide⟩
    else reset
  else if hq : 0<q.val ∧ q.val<9 then
    if predicate q.val x then ⟨q.val+1,by omega⟩ else reset
  else reset

def hitCode (q : State) (x : Token) : Bool :=
  decide (q.val=9 ∧ predicate 9 x)

def monitorOK (q : State) (x : Token) : Prop := hitCode q x=false

private def LocalIdentities (q : State) (x : Token) : Prop :=
  (∀ k : Fin 10,
    decode (delta q x) k.val ↔
      FinitePrefixMonitor.step 10 predicate (decode q) x k.val) ∧
  (monitorOK q x ↔
    ¬FinitePrefixMonitor.hit 10 predicate (decode q) x) ∧
  (delta q x).val≤10

private instance (q : State) (x : Token) :
    Decidable (LocalIdentities q x) := by
  unfold LocalIdentities FinitePrefixMonitor.step
    FinitePrefixMonitor.hit monitorOK
  infer_instance

/-- Closed state/token identities, with no graph or hidden-witness search. -/
private theorem local_identities (q : State) (x : Token) :
    LocalIdentities q x := by
  have checked : ∀ q' : State, ∀ v : Fin 19, ∀ l : Fin 2, ∀ p : Fin 6,
      LocalIdentities q' ⟨v,l,p⟩ := by
    decide +kernel
  exact checked q x.value x.low x.phase

theorem decode_reset : decode reset=FinitePrefixMonitor.empty := by
  funext k
  apply propext
  simp [decode,reset,FinitePrefixMonitor.empty]
  omega

theorem decode_step (q : State) (x : Token) :
    decode (delta q x)=
      FinitePrefixMonitor.step 10 predicate (decode q) x := by
  funext k
  apply propext
  by_cases hk : k<10
  · exact (local_identities q x).1 ⟨k,hk⟩
  · simp [decode,FinitePrefixMonitor.step,hk]

theorem monitorOK_iff (q : State) (x : Token) :
    monitorOK q x ↔
      ¬FinitePrefixMonitor.hit 10 predicate (decode q) x :=
  (local_identities q x).2.1

theorem delta_live (q : State) (x : Token) : (delta q x).val≤10 :=
  (local_identities q x).2.2

theorem unused_decode_empty (q : State) (hq : 11≤q.val) :
    decode q=FinitePrefixMonitor.empty := by
  funext k
  apply propext
  constructor
  · intro hk
    rcases hk with ⟨_,hk,he⟩
    omega
  · intro hk
    exact False.elim hk

theorem scan_decode_active (xs : Nat → Token) (t : Nat) :
    decode (FinitePrefixMonitor.encodedScan delta reset xs t)=
      FinitePrefixMonitor.Active 10 predicate xs t := by
  exact FinitePrefixMonitor.encoded_scan_active 10 predicate
    delta reset decode xs decode_reset decode_step t

def packedReset : PackedState :=
  FiniteFourteenStateEightWordMonitor.packedReset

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
    FiniteFourteenStateEightWordMonitor.packedReset
  rw [FiniteFourteenStateEightWordMonitor.digit_pack]
  exact decode_reset

theorem packed_decode_step (q : PackedState) (x : Observation) (d : Column) :
    packedDecode (packedDelta q x) d=
      FinitePrefixMonitor.step 10 (familyPredicate d) (packedDecode q d) x := by
  unfold packedDecode packedDelta
  rw [FiniteFourteenStateEightWordMonitor.digit_pack]
  exact decode_step (digit q d) (tokenAt x d)

theorem packed_monitorOK_iff (q : PackedState) (x : Observation) :
    packedMonitorOK q x ↔ ∀ d : Column,
      ¬FinitePrefixMonitor.hit 10 (familyPredicate d) (packedDecode q d) x := by
  constructor
  · intro h d
    exact (monitorOK_iff (digit q d) (tokenAt x d)).1 (h d)
  · intro h d
    exact (monitorOK_iff (digit q d) (tokenAt x d)).2 (h d)

/-- Absence of actual windows supplies every admissible finite scan step. -/
theorem packed_scan_noWord_admissible (xs : Nat → Observation) (n : Nat)
    (hNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 10 (familyPredicate d) xs n) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset xs t) (xs t) := by
  exact FinitePrefixMonitor.encoded_family_monitorOK
    (fun _ : Column => 10) familyPredicate
    packedDelta packedReset packedDecode packedMonitorOK xs n
    (fun _ => (by decide : 2≤(10 : Nat)))
    packed_decode_reset packed_decode_step packed_monitorOK_iff hNo

private theorem empty_scan_in_saved_path (xs : Nat → Observation)
    (states : Nat → PackedState)
    (hstep : ∀ t, states (t+1)=packedDelta (states t) (xs t))
    (d : Column) (t : Nat) :
    ∀ k, FinitePrefixMonitor.scan 10 (familyPredicate d) xs t k →
      packedDecode (states t) d k := by
  induction t with
  | zero =>
    intro k hk
    exact False.elim hk
  | succ t ih =>
    rw [hstep t,packed_decode_step]
    intro k hk
    change FinitePrefixMonitor.step 10 (familyPredicate d)
      (FinitePrefixMonitor.scan 10 (familyPredicate d) xs t) (xs t) k at hk
    rcases hk with ⟨hk0,hk10,hpred,hprev⟩
    refine ⟨hk0,hk10,hpred,?_⟩
    rcases hprev with hunit | hactive
    · exact Or.inl hunit
    · exact Or.inr (ih (k-1) hactive)

/-- Any valid saved-state path excludes the word, even with a nonempty
initial state. This supports a cyclic certificate without a seam reset. -/
theorem packed_path_excludes_word (xs : Nat → Observation)
    (states : Nat → PackedState)
    (hstep : ∀ t, states (t+1)=packedDelta (states t) (xs t))
    (hallow : ∀ t, packedMonitorOK (states t) (xs t))
    (d : Column) (s : Nat) :
    ¬FinitePrefixMonitor.Matches 10 (familyPredicate d) xs s := by
  intro hmatch
  have hhit := (FinitePrefixMonitor.hit_scan_iff_occurrence
    10 (familyPredicate d) xs (by decide : 2≤(10 : Nat)) (s+9)).2
      ⟨s,by omega,hmatch⟩
  apply ((packed_monitorOK_iff (states (s+9)) (xs (s+9))).1 (hallow (s+9))) d
  exact ⟨empty_scan_in_saved_path xs states hstep d (s+9) 9 hhit.1,hhit.2⟩

#print axioms decode_reset
#print axioms decode_step
#print axioms monitorOK_iff
#print axioms delta_live
#print axioms unused_decode_empty
#print axioms scan_decode_active
#print axioms packed_decode_reset
#print axioms packed_decode_step
#print axioms packed_monitorOK_iff
#print axioms packed_scan_noWord_admissible
#print axioms packed_path_excludes_word

end UniformSixRelaxationProbe.FiniteEightEightTenRowGapMonitor
