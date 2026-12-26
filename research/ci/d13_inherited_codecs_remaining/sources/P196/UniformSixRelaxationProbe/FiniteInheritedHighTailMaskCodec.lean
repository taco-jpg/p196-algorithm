import P196.UniformSixRelaxationProbe.FiniteBitPrefixCodec
import P196.UniformSixRelaxationProbe.FiniteFourteenStateEightWordMonitor
import P196.UniformSixRelaxationProbe.FiniteElevenSixteenHighTailMaskProjection

/-! All seven prefix bits and arbitrary initial masks are retained. Original parity tests remain at every offset. Only source inlets0,1,2 are fixed; inlets3..7, including the terminal inlet, remain free.
Local numeric identities reuse FiniteBitPrefixCodec; the scan endpoint directly
applies the accepted generic theorem. No new scan induction, stored parent tuple,
or retained-edge completeness is asserted. -/
namespace UniformSixRelaxationProbe.FiniteInheritedHighTailMaskCodec

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Token := FiniteFourteenStateEightWordMonitor.Token
abbrev State := FiniteBitPrefixCodec.State 7

def wordValue : Nat → Nat
  | 0 => 11
  | 1 => 8
  | 2 => 17
  | 3 => 16
  | 4 => 14
  | 5 => 9
  | 6 => 0
  | 7 => 0
  | _ => 0

def lowCondition (j : Nat) (x : Token) : Prop :=
  (j=0 → x.low.val=0) ∧ (j=1 → x.low.val=1) ∧ (j=2 → x.low.val=0)

def predicate (j : Nat) (x : Token) : Prop :=
  j<8 ∧ x.phase.val%2=j%2 ∧ x.value.val=wordValue j ∧ lowCondition j x

instance (j : Nat) (x : Token) : Decidable (predicate j x) := by
  unfold predicate lowCondition
  infer_instance

def reset : State := FiniteBitPrefixCodec.reset 7
def decode (q : State) : Nat → Prop := FiniteBitPrefixCodec.decode (n:=7) q
def delta (q : State) (x : Token) : State := FiniteBitPrefixCodec.delta 7 predicate q x
def monitorOK (q : State) (x : Token) : Prop := FiniteBitPrefixCodec.monitorOK (n:=7) predicate q x

instance (q : State) (x : Token) : Decidable (monitorOK q x) := by
  unfold monitorOK FiniteBitPrefixCodec.monitorOK FiniteBitPrefixCodec.decode
  infer_instance

def advance (q : State) (x : Token) : Option State :=
  if monitorOK q x then some (delta q x) else none

theorem next_bit (q : State) (x : Token) (j : Nat) (hj : j<7) :
    Nat.testBit (delta q x).val j =
      (decide (predicate j x) && (decide (j=0) || Nat.testBit q.val (j-1))) := by
  simpa [delta,FiniteBitPrefixCodec.delta,hj] using
    FiniteBitPrefixCodec.testBit_encode 7
      (fun k => decide (predicate k x) &&
        (decide (k=0) || Nat.testBit q.val (k-1))) j

theorem decode_reset : decode reset=FinitePrefixMonitor.empty := by
  exact FiniteBitPrefixCodec.decode_reset 7

theorem decode_step (q : State) (x : Token) :
    decode (delta q x)=FinitePrefixMonitor.step 8 predicate (decode q) x := by
  exact FiniteBitPrefixCodec.decode_step 7 predicate q x

theorem monitorOK_iff (q : State) (x : Token) :
    monitorOK q x ↔ ¬FinitePrefixMonitor.hit 8 predicate (decode q) x := by
  exact FiniteBitPrefixCodec.monitorOK_iff (n:=7) predicate q x

theorem matches_iff_mask (xs : Nat → Token) (s : Nat) :
    FinitePrefixMonitor.Matches 8 predicate xs s ↔
      (∀ j, j<8 → (xs (s+j)).phase.val%2=j%2) ∧
      FiniteElevenSixteenHighTailMaskProjection.ElevenSixteenHighTailPattern
        (fun i _ => (xs (s+i)).value.val)
        (fun i _ => (xs (s+i)).low.val) 0 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro j hj
      exact (h j hj).2.1
    · have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      have h3 := h 3 (by decide)
      have h4 := h 4 (by decide)
      have h5 := h 5 (by decide)
      have h6 := h 6 (by decide)
      have h7 := h 7 (by decide)
      clear h
      simp_all [predicate,wordValue,lowCondition,FiniteElevenSixteenHighTailMaskProjection.ElevenSixteenHighTailPattern]
  · rintro ⟨hphase,hmask⟩ j hj
    have hp := hphase j hj
    have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    clear hphase
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [predicate,wordValue,lowCondition,FiniteElevenSixteenHighTailMaskProjection.ElevenSixteenHighTailPattern]

theorem scan_noWord_monitorOK (xs : Nat → Token) (n : Nat)
    (hNo : FinitePrefixMonitor.NoWord 8 predicate xs n) :
    ∀ t, t<n →
      monitorOK (FinitePrefixMonitor.encodedScan delta reset xs t) (xs t) := by
  exact FinitePrefixMonitor.encoded_monitorOK 8 predicate delta reset
    decode monitorOK xs n (by decide) decode_reset decode_step monitorOK_iff hNo

#print axioms next_bit
#print axioms decode_reset
#print axioms decode_step
#print axioms monitorOK_iff
#print axioms matches_iff_mask
#print axioms scan_noWord_monitorOK
end UniformSixRelaxationProbe.FiniteInheritedHighTailMaskCodec
