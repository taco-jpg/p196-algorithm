import H3AltData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
theorem h3a_step_32 : H3AStepGate h3aNodes[32]! := by decide +kernel
theorem h3a_step_33 : H3AStepGate h3aNodes[33]! := by decide +kernel
theorem h3a_step_34 : H3AStepGate h3aNodes[34]! := by decide +kernel
theorem h3a_step_35 : H3AStepGate h3aNodes[35]! := by decide +kernel
theorem h3a_step_36 : H3AStepGate h3aNodes[36]! := by decide +kernel
theorem h3a_step_37 : H3AStepGate h3aNodes[37]! := by decide +kernel
theorem h3a_step_38 : H3AStepGate h3aNodes[38]! := by decide +kernel
theorem h3a_step_39 : H3AStepGate h3aNodes[39]! := by decide +kernel
theorem h3a_step_batch_32 (i : Fin 8) : H3AStepGate h3aNodes[i.val+32]! := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · have hi : i = (0 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_32
  · have hi : i = (1 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_33
  · have hi : i = (2 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_34
  · have hi : i = (3 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_35
  · have hi : i = (4 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_36
  · have hi : i = (5 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_37
  · have hi : i = (6 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_38
  · have hi : i = (7 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_39
#print axioms h3a_step_32
#print axioms h3a_step_33
#print axioms h3a_step_34
#print axioms h3a_step_35
#print axioms h3a_step_36
#print axioms h3a_step_37
#print axioms h3a_step_38
#print axioms h3a_step_39
#print axioms h3a_step_batch_32
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
