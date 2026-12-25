import P196.UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor

/-! Exact all-prefix monitoring for the new eighteen-row word.
States0..17 encode empty or a single proper-prefix length. State18 encodes
the simultaneous lengths1 and12, caused by the repeated initial token at
offset11. The next token separates those prefixes (values6 versus8).
The generic accepted prefix theorems retain arbitrary initial-state seams.
Only the initial token requires even phase; source low ports0..16 are fixed,
and the terminal row17 inlet is free. No physical realization is asserted. -/
namespace UniformSixRelaxationProbe.FiniteFourSixEighteenMonitor
open FiniteFourteenStateEightWordMonitor (Token Column Observation tokenAt)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev State := Fin 19
abbrev PackedState := Fin 6859

def wordValue : Nat → Nat
  | 0 => 4
  | 1 => 6
  | 2 => 14
  | 3 => 9
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 7
  | 8 => 15
  | 9 => 5
  | 10 => 11
  | 11 => 4
  | 12 => 8
  | 13 => 16
  | 14 => 14
  | 15 => 10
  | 16 => 2
  | 17 => 2
  | _ => 0

def lowValue : Nat → Nat
  | 1 => 1
  | 3 => 1
  | 7 => 1
  | 9 => 1
  | 13 => 1
  | 15 => 1
  | _ => 0

def predicate (j : Nat) (x : Token) : Prop :=
  x.value.val=wordValue j ∧
    (j=0 → x.phase.val%2=0) ∧
    (j<17 → x.low.val=lowValue j)

instance (j : Nat) (x : Token) : Decidable (predicate j x) := by
  unfold predicate
  infer_instance

def decode (q : State) (k : Nat) : Prop :=
  0<k ∧ k<18 ∧
    ((k=q.val ∧ q.val<18) ∨ (q.val=18 ∧ (k=1 ∨ k=12)))

instance (q : State) (k : Nat) : Decidable (decode q k) := by
  unfold decode
  infer_instance

def reset : State := ⟨0,by decide⟩

def delta (q : State) (x : Token) : State :=
  if predicate 0 x then
    if q.val=11 then ⟨18,by decide⟩ else ⟨1,by decide⟩
  else if q.val=18 then
    if predicate 1 x then ⟨2,by decide⟩
    else if predicate 12 x then ⟨13,by decide⟩ else reset
  else if hq : 0<q.val ∧ q.val<17 then
    if predicate q.val x then ⟨q.val+1,by omega⟩ else reset
  else reset

def hitCode (q : State) (x : Token) : Bool :=
  decide (q.val=17 ∧ predicate 17 x)

def monitorOK (q : State) (x : Token) : Prop := hitCode q x=false

private def LocalIdentities (q : State) (x : Token) : Prop :=
  (∀ k : Fin 18,
    decode (delta q x) k.val ↔
      FinitePrefixMonitor.step 18 predicate (decode q) x k.val) ∧
  (monitorOK q x ↔
    ¬FinitePrefixMonitor.hit 18 predicate (decode q) x) ∧
  (delta q x).val≤18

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
      FinitePrefixMonitor.step 18 predicate (decode q) x := by
  funext k
  apply propext
  by_cases hk : k<18
  · exact (local_identities q x).1 ⟨k,hk⟩
  · simp [decode,FinitePrefixMonitor.step,hk]

theorem monitorOK_iff (q : State) (x : Token) :
    monitorOK q x ↔
      ¬FinitePrefixMonitor.hit 18 predicate (decode q) x :=
  (local_identities q x).2.1

theorem delta_live (q : State) (x : Token) : (delta q x).val≤18 :=
  (local_identities q x).2.2

theorem overlap_decode (k : Nat) :
    decode ⟨18,by decide⟩ k ↔ k=1 ∨ k=12 := by
  dsimp [decode]
  omega

theorem scan_decode_active (xs : Nat → Token) (t : Nat) :
    decode (FinitePrefixMonitor.encodedScan delta reset xs t)=
      FinitePrefixMonitor.Active 18 predicate xs t := by
  exact FinitePrefixMonitor.encoded_scan_active 18 predicate
    delta reset decode xs decode_reset decode_step t

def pack (f : Column → State) : PackedState :=
  ⟨(f 0).val+19*(f 1).val+361*(f 2).val,by
    have h0 := (f 0).isLt
    have h1 := (f 1).isLt
    have h2 := (f 2).isLt
    omega⟩

def digit (q : PackedState) (d : Column) : State :=
  if d.val=0 then ⟨q.val%19,Nat.mod_lt _ (by decide)⟩
  else if d.val=1 then ⟨(q.val/19)%19,Nat.mod_lt _ (by decide)⟩
  else ⟨q.val/361,by have hq := q.isLt; omega⟩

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
    change ((f 0).val+19*(f 1).val+361*(f 2).val)%19=(f 0).val
    omega
  · have he : d=1 := Fin.eq_of_val_eq hd
    subst d
    apply Fin.eq_of_val_eq
    change (((f 0).val+19*(f 1).val+361*(f 2).val)/19)%19=(f 1).val
    omega
  · have he : d=2 := Fin.eq_of_val_eq hd
    subst d
    apply Fin.eq_of_val_eq
    change ((f 0).val+19*(f 1).val+361*(f 2).val)/361=(f 2).val
    omega

theorem pack_digit (q : PackedState) : pack (digit q)=q := by
  apply Fin.eq_of_val_eq
  change q.val%19+19*((q.val/19)%19)+361*(q.val/361)=q.val
  omega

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
    FiniteFourteenStateEightWordMonitor.packedReset
  rw [digit_pack]
  exact decode_reset

theorem packed_decode_step (q : PackedState) (x : Observation) (d : Column) :
    packedDecode (packedDelta q x) d=
      FinitePrefixMonitor.step 18 (familyPredicate d) (packedDecode q d) x := by
  unfold packedDecode packedDelta
  rw [digit_pack]
  exact decode_step (digit q d) (tokenAt x d)

theorem packed_monitorOK_iff (q : PackedState) (x : Observation) :
    packedMonitorOK q x ↔ ∀ d : Column,
      ¬FinitePrefixMonitor.hit 18 (familyPredicate d) (packedDecode q d) x := by
  constructor
  · intro h d
    exact (monitorOK_iff (digit q d) (tokenAt x d)).1 (h d)
  · intro h d
    exact (monitorOK_iff (digit q d) (tokenAt x d)).2 (h d)

/-- Absence of actual windows supplies every admissible finite scan step. -/
theorem packed_scan_noWord_admissible (xs : Nat → Observation) (n : Nat)
    (hNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 18 (familyPredicate d) xs n) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset xs t) (xs t) := by
  exact FinitePrefixMonitor.encoded_family_monitorOK
    (fun _ : Column => 18) familyPredicate
    packedDelta packedReset packedDecode packedMonitorOK xs n
    (fun _ => (by decide : 2≤(18 : Nat)))
    packed_decode_reset packed_decode_step packed_monitorOK_iff hNo

private theorem empty_scan_in_saved_path (xs : Nat → Observation)
    (states : Nat → PackedState)
    (hstep : ∀ t, states (t+1)=packedDelta (states t) (xs t))
    (d : Column) (t : Nat) :
    ∀ k, FinitePrefixMonitor.scan 18 (familyPredicate d) xs t k →
      packedDecode (states t) d k := by
  induction t with
  | zero =>
    intro k hk
    exact False.elim hk
  | succ t ih =>
    rw [hstep t,packed_decode_step]
    intro k hk
    change FinitePrefixMonitor.step 18 (familyPredicate d)
      (FinitePrefixMonitor.scan 18 (familyPredicate d) xs t) (xs t) k at hk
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
    ¬FinitePrefixMonitor.Matches 18 (familyPredicate d) xs s := by
  intro hmatch
  have hhit := (FinitePrefixMonitor.hit_scan_iff_occurrence
    18 (familyPredicate d) xs (by decide : 2≤(18 : Nat)) (s+17)).2
      ⟨s,by omega,hmatch⟩
  apply ((packed_monitorOK_iff (states (s+17)) (xs (s+17))).1 (hallow (s+17))) d
  exact ⟨empty_scan_in_saved_path xs states hstep d (s+17) 17 hhit.1,hhit.2⟩


#print axioms decode_reset
#print axioms decode_step
#print axioms monitorOK_iff
#print axioms delta_live
#print axioms overlap_decode
#print axioms scan_decode_active
#print axioms digit_pack
#print axioms pack_digit
#print axioms packed_reset_zero
#print axioms packed_decode_reset
#print axioms packed_decode_step
#print axioms packed_monitorOK_iff
#print axioms packed_scan_noWord_admissible
#print axioms packed_path_excludes_word
end UniformSixRelaxationProbe.FiniteFourSixEighteenMonitor
