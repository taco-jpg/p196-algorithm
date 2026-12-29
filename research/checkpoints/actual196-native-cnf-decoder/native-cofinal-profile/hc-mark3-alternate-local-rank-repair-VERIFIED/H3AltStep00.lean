import H3AltData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
theorem h3a_step_0 : H3AStepGate h3aNodes[0]! := by decide +kernel
theorem h3a_step_1 : H3AStepGate h3aNodes[1]! := by decide +kernel
theorem h3a_step_2 : H3AStepGate h3aNodes[2]! := by decide +kernel
theorem h3a_step_3 : H3AStepGate h3aNodes[3]! := by decide +kernel
theorem h3a_step_4 : H3AStepGate h3aNodes[4]! := by decide +kernel
theorem h3a_step_5 : H3AStepGate h3aNodes[5]! := by decide +kernel
theorem h3a_step_6 : H3AStepGate h3aNodes[6]! := by decide +kernel
theorem h3a_step_7 : H3AStepGate h3aNodes[7]! := by decide +kernel
theorem h3a_step_batch_0 (i : Fin 8) : H3AStepGate h3aNodes[i.val+0]! := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · have hi : i = (0 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_0
  · have hi : i = (1 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_1
  · have hi : i = (2 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_2
  · have hi : i = (3 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_3
  · have hi : i = (4 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_4
  · have hi : i = (5 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_5
  · have hi : i = (6 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_6
  · have hi : i = (7 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_7
#print axioms h3a_step_0
#print axioms h3a_step_1
#print axioms h3a_step_2
#print axioms h3a_step_3
#print axioms h3a_step_4
#print axioms h3a_step_5
#print axioms h3a_step_6
#print axioms h3a_step_7
#print axioms h3a_step_batch_0
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
