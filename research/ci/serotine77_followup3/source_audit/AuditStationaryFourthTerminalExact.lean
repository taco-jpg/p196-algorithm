import P196.UniformSixRelaxationProbe.StationaryFourthTerminalExact

open UniformSixRelaxationProbe.StationaryTripleCycle
open UniformSixRelaxationProbe.StationaryFourthTerminalBridge

set_option autoImplicit false
set_option Elab.async false

example (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k) :
    (∀ s, s<T →
      Step (phase s) (rowOf w z x v k s) (rowOf w z x v k (s+1))) ↔
      T=0 ∨ Valid (phase T) (rowOf w z x v k T) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalExact.witness_steps_iff_terminal_contract
    T w z x b v k h

#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalExact.witness_steps_iff_terminal_contract
