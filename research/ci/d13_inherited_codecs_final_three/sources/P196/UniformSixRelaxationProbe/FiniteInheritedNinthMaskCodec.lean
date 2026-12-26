import P196.UniformSixRelaxationProbe.FiniteBitPrefixCodec
import P196.UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor

/-! The original twelve-bit Ninth mask, with its four classified families.
The stored bits retain all proper prefixes, including arbitrary initial masks.
This supplies local identities for the existing generic prefix theorem.
The total proper-prefix update remains separate from rejection. -/
namespace UniformSixRelaxationProbe.FiniteInheritedNinthMaskCodec

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Token := FiniteFourteenStateEightWordMonitor.Token
abbrev State := FiniteBitPrefixCodec.State 12
abbrev Variant := Fin 4

def commonValue : Nat → Nat
  | 0 => 8
  | 1 => 16
  | 2 => 14
  | 3 => 9
  | _ => 0

def common (j : Nat) (x : Token) : Prop :=
  x.phase.val%2=j%2 ∧ x.value.val=commonValue j

instance (j : Nat) (x : Token) : Decidable (common j x) := by
  unfold common
  infer_instance

def seventh (branch low : Nat) (x : Token) : Prop :=
  x.phase.val%2=1 ∧ x.value.val=(if branch=0 then 6 else 8) ∧
    x.low.val=low

instance (branch low : Nat) (x : Token) :
    Decidable (seventh branch low x) := by
  unfold seventh
  infer_instance

def terminal (v : Variant) (x : Token) : Prop :=
  x.phase.val%2=0 ∧
    (v.val%2=0 ∨
      x.value.val<(if v.val/2=0 then 13 else 17) ∨
      (if v.val/2=0 then 14 else 18)<x.value.val)

/-- Variant bits are source low6=floor(v/2), followed by source low7=v%2. -/
def familyPredicate (v : Variant) (j : Nat) (x : Token) : Prop :=
  match j with
  | 0 => common 0 x
  | 1 => common 1 x
  | 2 => common 2 x
  | 3 => common 3 x
  | 4 => common 4 x
  | 5 => common 5 x
  | 6 => common 6 x ∧ x.low.val=v.val/2
  | 7 => seventh (v.val/2) (v.val%2) x
  | 8 => terminal v x
  | _ => False

/-- Zero-based proper-prefix position to its original stored bit. -/
def bitIndex (v : Variant) (j : Nat) : Nat :=
  if j<6 then j else if j=6 then 6+v.val/2 else 8+v.val

def decode (q : State) (v : Variant) (k : Nat) : Prop :=
  0<k ∧ k<9 ∧ Nat.testBit q.val (bitIndex v (k-1))=true

def reset : State := FiniteBitPrefixCodec.reset 12

/-- Exact original numeric layout: six common bits, two low6 bits, four low7 bits. -/
def nextBit (q : State) (x : Token) : Nat → Bool
  | 0 => decide (common 0 x)
  | 1 => Nat.testBit q.val 0 && decide (common 1 x)
  | 2 => Nat.testBit q.val 1 && decide (common 2 x)
  | 3 => Nat.testBit q.val 2 && decide (common 3 x)
  | 4 => Nat.testBit q.val 3 && decide (common 4 x)
  | 5 => Nat.testBit q.val 4 && decide (common 5 x)
  | 6 => Nat.testBit q.val 5 && decide (common 6 x ∧ x.low.val=0)
  | 7 => Nat.testBit q.val 5 && decide (common 6 x ∧ x.low.val=1)
  | 8 => Nat.testBit q.val 6 && decide (seventh 0 0 x)
  | 9 => Nat.testBit q.val 6 && decide (seventh 0 1 x)
  | 10 => Nat.testBit q.val 7 && decide (seventh 1 0 x)
  | 11 => Nat.testBit q.val 7 && decide (seventh 1 1 x)
  | _ => false

def delta (q : State) (x : Token) : State :=
  FiniteBitPrefixCodec.encode 12 (nextBit q x)

def monitorOK (q : State) (x : Token) : Prop :=
  ∀ v : Variant, ¬(Nat.testBit q.val (8+v.val)=true ∧ terminal v x)

theorem next_bit (q : State) (x : Token) (j : Nat) (hj : j<12) :
    Nat.testBit (delta q x).val j=nextBit q x j := by
  simpa [delta,hj] using
    FiniteBitPrefixCodec.testBit_encode 12 (nextBit q x) j

theorem decode_reset (v : Variant) :
    decode reset v=FinitePrefixMonitor.empty := by
  funext k
  apply propext
  simp [decode,reset,FiniteBitPrefixCodec.reset,FinitePrefixMonitor.empty]

/-- Symbolic bit identities only; neither the4096 states nor tokens are enumerated. -/
theorem decode_step (q : State) (x : Token) (v : Variant) :
    decode (delta q x) v =
      FinitePrefixMonitor.step 9 (familyPredicate v) (decode q v) x := by
  funext k
  apply propext
  by_cases hk : k<9
  · have kc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by
      omega
    rcases v with ⟨v,hv⟩
    have vc : v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
    rcases vc with rfl | rfl | rfl | rfl <;>
      rcases kc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [decode,delta,FiniteBitPrefixCodec.testBit_encode,bitIndex,
        nextBit,familyPredicate,FinitePrefixMonitor.step,
        and_assoc,and_left_comm,and_comm]
    all_goals
      have hbit := next_bit q x 0 (by decide)
      have hzero : Nat.testBit (delta q x).val 0 = true ↔ common 0 x := by
        rw [hbit]
        simp [nextBit]
      simpa [delta] using hzero
  · simp [decode,FinitePrefixMonitor.step,hk]

theorem monitorOK_iff (q : State) (x : Token) :
    monitorOK q x ↔
      ∀ v : Variant,
        ¬FinitePrefixMonitor.hit 9 (familyPredicate v) (decode q v) x := by
  simp [monitorOK,FinitePrefixMonitor.hit,decode,bitIndex,familyPredicate]

#print axioms next_bit
#print axioms decode_reset
#print axioms decode_step
#print axioms monitorOK_iff
end UniformSixRelaxationProbe.FiniteInheritedNinthMaskCodec
