import H3AltData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
theorem h3a_step_40 : H3AStepGate h3aNodes[40]! := by decide +kernel
theorem h3a_step_41 : H3AStepGate h3aNodes[41]! := by decide +kernel
theorem h3a_step_42 : H3AStepGate h3aNodes[42]! := by decide +kernel
theorem h3a_step_43 : H3AStepGate h3aNodes[43]! := by decide +kernel
theorem h3a_step_44 : H3AStepGate h3aNodes[44]! := by decide +kernel
theorem h3a_step_45 : H3AStepGate h3aNodes[45]! := by decide +kernel
theorem h3a_step_46 : H3AStepGate h3aNodes[46]! := by decide +kernel
theorem h3a_step_47 : H3AStepGate h3aNodes[47]! := by decide +kernel
theorem h3a_step_batch_40 (i : Fin 8) : H3AStepGate h3aNodes[i.val+40]! := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · have hi : i = (0 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_40
  · have hi : i = (1 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_41
  · have hi : i = (2 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_42
  · have hi : i = (3 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_43
  · have hi : i = (4 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_44
  · have hi : i = (5 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_45
  · have hi : i = (6 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_46
  · have hi : i = (7 : Fin 8) := Fin.ext h
    subst i
    exact h3a_step_47
#print axioms h3a_step_40
#print axioms h3a_step_41
#print axioms h3a_step_42
#print axioms h3a_step_43
#print axioms h3a_step_44
#print axioms h3a_step_45
#print axioms h3a_step_46
#print axioms h3a_step_47
#print axioms h3a_step_batch_40
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
