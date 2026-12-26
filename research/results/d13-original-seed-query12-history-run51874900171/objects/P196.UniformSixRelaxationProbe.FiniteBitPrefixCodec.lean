import P196.UniformSixRelaxationProbe.FinitePrefixMonitor
import Init.Data.BitVec.Lemmas
import Init.Data.List.OfFn

/-! A numeric codec for all proper prefixes, using one bit per length.
This supplies the local identities required by the accepted generic
prefix-scan theorem. It does not repeat its stream induction.

For the historical seven-bit masks, bit k-1 records prefix length k.
The total next-state map is separate from rejection, including on tokens
that reject. No saved-table membership or concrete row data is asserted. -/
namespace UniformSixRelaxationProbe.FiniteBitPrefixCodec

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

universe u

abbrev State (n : Nat) := Fin (2^n)

/-- Reuse the pinned core library's little-endian bit-vector constructor. -/
def encode (n : Nat) (f : Nat → Bool) : State n :=
  let bs := List.ofFn (fun i : Fin n => f i.val)
  let v := BitVec.ofBoolListLE bs
  ⟨v.toNat,by simpa only [v,bs,List.length_ofFn] using v.isLt⟩

/-- The existing core-library packing identity supplies each stored bit. -/
theorem testBit_encode (n : Nat) (f : Nat → Bool) (i : Nat) :
    Nat.testBit (encode n f).val i = (decide (i<n) && f i) := by
  change (BitVec.ofBoolListLE (List.ofFn (fun j : Fin n => f j.val))).getLsbD i =
    (decide (i<n) && f i)
  rw [BitVec.getLsb_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  by_cases hi : i<n <;> simp [hi]

def reset (n : Nat) : State n :=
  ⟨0,Nat.pow_pos (by decide)⟩

def decode {n : Nat} (q : State n) (k : Nat) : Prop :=
  0<k ∧ k≤n ∧ Nat.testBit q.val (k-1)=true

/-- Every supplied predicate is a token test, not a saved graph lookup. -/
def delta {α : Type u} (n : Nat) (p : Nat → α → Prop)
    [∀ j x, Decidable (p j x)] (q : State n) (x : α) : State n :=
  encode n (fun j =>
    decide (p j x) && (decide (j=0) || Nat.testBit q.val (j-1)))

def monitorOK {α : Type u} {n : Nat}
    (p : Nat → α → Prop) (q : State n) (x : α) : Prop :=
  ¬(decode q n ∧ p n x)

theorem decode_reset (n : Nat) :
    decode (reset n)=FinitePrefixMonitor.empty := by
  funext k
  apply propext
  simp [decode,reset,FinitePrefixMonitor.empty]

theorem decode_step {α : Type u} (n : Nat) (p : Nat → α → Prop)
    [∀ j x, Decidable (p j x)] (q : State n) (x : α) :
    decode (delta n p q x)=
      FinitePrefixMonitor.step (n+1) p (decode q) x := by
  funext k
  apply propext
  cases k with
  | zero =>
    simp [decode,FinitePrefixMonitor.step]
  | succ j =>
    have hbit :
        Nat.testBit (delta n p q x).val j =
          (decide (j<n) &&
            (decide (p j x) && (decide (j=0) || Nat.testBit q.val (j-1)))) :=
      testBit_encode n
        (fun r => decide (p r x) &&
          (decide (r=0) || Nat.testBit q.val (r-1))) j
    by_cases hj : j<n
    · have hle : j+1≤n := by omega
      have hlt : j+1<n+1 := by omega
      by_cases hz : j=0
      · subst j
        simp [decode,FinitePrefixMonitor.step,hbit,hj,hle,hlt]
      · have hpos : 0<j := by omega
        have hjle : j≤n := by omega
        have hne : j+1≠1 := by omega
        simp [decode,FinitePrefixMonitor.step,hbit,hj,hle,hlt,hz,hpos,hjle,hne]
    · have hnle : ¬j+1≤n := by omega
      have hnlt : ¬j+1<n+1 := by omega
      simp [decode,FinitePrefixMonitor.step,hbit,hj,hnle,hnlt]

theorem monitorOK_iff {α : Type u} {n : Nat}
    (p : Nat → α → Prop) (q : State n) (x : α) :
    monitorOK p q x ↔
      ¬FinitePrefixMonitor.hit (n+1) p (decode q) x := by
  simp [monitorOK,FinitePrefixMonitor.hit]

#print axioms testBit_encode
#print axioms decode_reset
#print axioms decode_step
#print axioms monitorOK_iff
end UniformSixRelaxationProbe.FiniteBitPrefixCodec
