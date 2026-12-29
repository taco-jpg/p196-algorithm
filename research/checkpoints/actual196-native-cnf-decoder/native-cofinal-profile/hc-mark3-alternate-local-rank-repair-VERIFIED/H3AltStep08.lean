import H3AltData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
theorem h3a_step_8 : H3AStepGate h3aNodes[8]! := by decide +kernel
theorem h3a_step_9 : H3AStepGate h3aNodes[9]! := by decide +kernel
theorem h3a_step_10 : H3AStepGate h3aNodes[10]! := by decide +kernel
theorem h3a_step_11 : H3AStepGate h3aNodes[11]! := by decide +kernel
theorem h3a_step_12 : H3AStepGate h3aNodes[12]! := by decide +kernel
theorem h3a_step_13 : H3AStepGate h3aNodes[13]! := by decide +kernel
theorem h3a_step_14 : H3AStepGate h3aNodes[14]! := by decide +kernel
theorem h3a_step_15 : H3AStepGate h3aNodes[15]! := by decide +kernel
theorem h3a_step_batch_8 (i : Fin 8) : H3AStepGate h3aNodes[i.val+8]! := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · have hi : i = (0 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_8
  · have hi : i = (1 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_9
  · have hi : i = (2 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_10
  · have hi : i = (3 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_11
  · have hi : i = (4 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_12
  · have hi : i = (5 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_13
  · have hi : i = (6 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_14
  · have hi : i = (7 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_15
#print axioms h3a_step_8
#print axioms h3a_step_9
#print axioms h3a_step_10
#print axioms h3a_step_11
#print axioms h3a_step_12
#print axioms h3a_step_13
#print axioms h3a_step_14
#print axioms h3a_step_15
#print axioms h3a_step_batch_8
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
