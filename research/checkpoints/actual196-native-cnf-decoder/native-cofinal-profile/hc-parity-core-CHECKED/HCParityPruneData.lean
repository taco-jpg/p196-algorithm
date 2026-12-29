import HCResidueGapExact
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

/-- Pure DFA parity exclusions; no unproved physical trace completeness. -/
def compactParityForbidden : List (Fin 223 × Fin 2) := [(0,1),(2,0),(4,0),(7,0),(11,0),(14,0),(29,1),(31,1),(55,1),(58,1),(64,1),(69,1),(88,0),(89,0),(90,0),(91,0),(115,0),(117,0),(146,0),(162,1),(163,1),(164,1),(165,1),(167,1),(168,1),(177,1),(178,1),(194,0),(195,0),(196,0),(197,0),(198,0),(199,0),(206,1),(207,1),(213,0),(214,0),(217,1),(218,1),(220,0),(221,0)]
def centerParityExtraForbidden : List (Fin 223 × Fin 145 × Fin 2) :=
  [(17,17,0),(41,73,1),(50,82,1),(95,138,0)]
def centerParityExtraTargets : List (Fin 223) := [17,41,50,95]

theorem extra_targets_anc : ∀ a∈centerParityExtraTargets, a∈gapAnc := by decide +kernel
theorem extra_target_member (a : Fin 223) (c : Fin 145) (r : Fin 2)
    (h : (a,c,r)∈centerParityExtraForbidden) : a∈centerParityExtraTargets := by
  simp only [centerParityExtraForbidden,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with h|h|h|h <;> have hh := congrArg Prod.fst h <;> dsimp at hh <;> rw [hh] <;> decide

def CompParityStepGate (a : Fin 223) : Prop :=
  ∀ (r : Fin 2) (q : Fin 19), (a,r)∉compactParityForbidden →
    (compact.step a q.val,gapFlip r)∉compactParityForbidden
instance compParityStepDec (a : Fin 223) : Decidable (CompParityStepGate a) := by
  unfold CompParityStepGate
  infer_instance

def ExtraParityStepGate (a : Fin 223) : Prop :=
  ∀ c∈center2Fiber a, ∀ (r : Fin 2) (q : Fin 19),
    (a,r)∉compactParityForbidden → (a,c,r)∉centerParityExtraForbidden →
    (compact.step a q.val,c2Min.step c q.val,gapFlip r)∉centerParityExtraForbidden
instance extraParityStepDec (a : Fin 223) : Decidable (ExtraParityStepGate a) := by
  unfold ExtraParityStepGate
  infer_instance

/-- Extra C-specific forbidden states can only be entered from the
    already-checked backward ancestor set of size 22. -/
theorem extra_parity_small_gate : ∀ a∈gapAnc, ExtraParityStepGate a := by decide +kernel

theorem comp_parity_start : (compact.start,(0:Fin 2))∉compactParityForbidden := by decide +kernel
theorem extra_parity_start : (compact.start,c2Min.start,(0:Fin 2))∉centerParityExtraForbidden := by decide +kernel

#print axioms extra_targets_anc
#print axioms extra_target_member
#print axioms extra_parity_small_gate
#print axioms comp_parity_start
#print axioms extra_parity_start
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
