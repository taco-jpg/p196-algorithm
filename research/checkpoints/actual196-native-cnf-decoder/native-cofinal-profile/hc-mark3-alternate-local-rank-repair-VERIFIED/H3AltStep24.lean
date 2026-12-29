import H3AltData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
theorem h3a_step_24 : H3AStepGate h3aNodes[24]! := by decide +kernel
theorem h3a_step_25 : H3AStepGate h3aNodes[25]! := by decide +kernel
theorem h3a_step_26 : H3AStepGate h3aNodes[26]! := by decide +kernel
theorem h3a_step_27 : H3AStepGate h3aNodes[27]! := by decide +kernel
theorem h3a_step_28 : H3AStepGate h3aNodes[28]! := by decide +kernel
theorem h3a_step_29 : H3AStepGate h3aNodes[29]! := by decide +kernel
theorem h3a_step_30 : H3AStepGate h3aNodes[30]! := by decide +kernel
theorem h3a_step_31 : H3AStepGate h3aNodes[31]! := by decide +kernel
theorem h3a_step_batch_24 (i : Fin 8) : H3AStepGate h3aNodes[i.val+24]! := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · have hi : i = (0 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_24
  · have hi : i = (1 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_25
  · have hi : i = (2 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_26
  · have hi : i = (3 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_27
  · have hi : i = (4 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_28
  · have hi : i = (5 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_29
  · have hi : i = (6 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_30
  · have hi : i = (7 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_31
#print axioms h3a_step_24
#print axioms h3a_step_25
#print axioms h3a_step_26
#print axioms h3a_step_27
#print axioms h3a_step_28
#print axioms h3a_step_29
#print axioms h3a_step_30
#print axioms h3a_step_31
#print axioms h3a_step_batch_24
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
