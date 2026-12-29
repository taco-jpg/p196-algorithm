import H3AltData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
theorem h3a_step_16 : H3AStepGate h3aNodes[16]! := by decide +kernel
theorem h3a_step_17 : H3AStepGate h3aNodes[17]! := by decide +kernel
theorem h3a_step_18 : H3AStepGate h3aNodes[18]! := by decide +kernel
theorem h3a_step_19 : H3AStepGate h3aNodes[19]! := by decide +kernel
theorem h3a_step_20 : H3AStepGate h3aNodes[20]! := by decide +kernel
theorem h3a_step_21 : H3AStepGate h3aNodes[21]! := by decide +kernel
theorem h3a_step_22 : H3AStepGate h3aNodes[22]! := by decide +kernel
theorem h3a_step_23 : H3AStepGate h3aNodes[23]! := by decide +kernel
theorem h3a_step_batch_16 (i : Fin 8) : H3AStepGate h3aNodes[i.val+16]! := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · have hi : i = (0 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_16
  · have hi : i = (1 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_17
  · have hi : i = (2 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_18
  · have hi : i = (3 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_19
  · have hi : i = (4 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_20
  · have hi : i = (5 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_21
  · have hi : i = (6 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_22
  · have hi : i = (7 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_23
#print axioms h3a_step_16
#print axioms h3a_step_17
#print axioms h3a_step_18
#print axioms h3a_step_19
#print axioms h3a_step_20
#print axioms h3a_step_21
#print axioms h3a_step_22
#print axioms h3a_step_23
#print axioms h3a_step_batch_16
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
