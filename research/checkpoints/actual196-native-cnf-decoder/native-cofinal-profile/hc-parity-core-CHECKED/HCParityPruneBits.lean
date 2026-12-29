import HCParityPruneData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def compactParityBadBits : Nat := 14640562550007130759472750601400606455693010006112457421076411443282322246604529073718718046666711218597718856008864219319429266161938
def compBadBit (a : Fin 223) (p : Fin 2) : Bool := compactParityBadBits.testBit (2*a.val+p.val)
theorem comp_bad_bit_equiv : ∀ (a : Fin 223) (p : Fin 2),
    compBadBit a p=true ↔ (a,p)∈compactParityForbidden := by decide +kernel

/-- One shared compact successor lookup, both parity implications,
    two single-bit tests instead of repeated List membership. -/
def CompBitStep (a : Fin 223) (q : Fin 19) : Prop :=
  let b := compact.step a q.val
  (compBadBit b 1=true → compBadBit a 0=true) ∧
  (compBadBit b 0=true → compBadBit a 1=true)
instance compBitStepDec (a : Fin 223) (q : Fin 19) : Decidable (CompBitStep a q) := by
  unfold CompBitStep
  infer_instance

theorem comp_bit_step_sound (a : Fin 223) (r : Fin 2) (q : Fin 19)
    (h : CompBitStep a q) (hn : (a,r)∉compactParityForbidden) :
    (compact.step a q.val,gapFlip r)∉compactParityForbidden := by
  intro ht
  have hr : r=0 ∨ r=1 := by have := r.isLt; omega
  rcases hr with rfl|rfl
  · exact hn ((comp_bad_bit_equiv a 0).1 (h.1 ((comp_bad_bit_equiv _ 1).2 ht)))
  · exact hn ((comp_bad_bit_equiv a 1).1 (h.2 ((comp_bad_bit_equiv _ 0).2 ht)))

#print axioms comp_bad_bit_equiv
#print axioms comp_bit_step_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
