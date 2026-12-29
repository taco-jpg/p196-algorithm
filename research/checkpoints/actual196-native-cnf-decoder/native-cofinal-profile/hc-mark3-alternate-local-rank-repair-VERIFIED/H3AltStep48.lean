import H3AltData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
theorem h3a_step_48 : H3AStepGate h3aNodes[48]! := by decide +kernel
theorem h3a_step_49 : H3AStepGate h3aNodes[49]! := by decide +kernel
theorem h3a_step_50 : H3AStepGate h3aNodes[50]! := by decide +kernel
theorem h3a_step_51 : H3AStepGate h3aNodes[51]! := by decide +kernel
theorem h3a_step_batch_48 (i : Fin 4) : H3AStepGate h3aNodes[i.val+48]! := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases h with h | h | h | h
  · have hi : i = (0 : Fin 4) := Fin.ext h
    subst i
    exact h3a_step_48
  · have hi : i = (1 : Fin 4) := Fin.ext h
    subst i
    exact h3a_step_49
  · have hi : i = (2 : Fin 4) := Fin.ext h
    subst i
    exact h3a_step_50
  · have hi : i = (3 : Fin 4) := Fin.ext h
    subst i
    exact h3a_step_51
#print axioms h3a_step_48
#print axioms h3a_step_49
#print axioms h3a_step_50
#print axioms h3a_step_51
#print axioms h3a_step_batch_48
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
