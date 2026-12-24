import P196.UniformSixRelaxationProbe.StationaryFourthTerminalBridge

namespace UniformSixRelaxationProbe.StationaryFourthTerminalBridge
open StationaryTripleCycle StationaryTripleTailBridge
open StationaryFourthProjection StationaryFourthStream

set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (T : Nat) (w z x b : Nat → Nat),
    ProjectedFourthUpTo T uniform w z x b ↔
      ∃ v k : Nat → Nat, ReferenceFourthWitness T w z x b v k :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.projected_iff_same_witnesses

example :
    ∀ (T : Nat) (w z x b v k : Nat → Nat)
    (_h : ReferenceFourthWitness T w z x b v k)
    (s : Nat) (_hs : s<T),
    Valid (phase s) (rowOf w z x v k s) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.witness_source_valid

example :
    ∀ (T : Nat) (w z x b v k : Nat → Nat)
    (_h : ReferenceFourthWitness T w z x b v k)
    (s : Nat) (_hs : s<T)
    (_htarget : Valid (phase (s+1)) (rowOf w z x v k (s+1))),
    Step (phase s) (rowOf w z x v k s) (rowOf w z x v k (s+1)) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.witness_step_of_target_valid

example :
    ∀ (T N : Nat) (w z x b v k : Nat → Nat)
    (_h : ReferenceFourthWitness T w z x b v k)
    (_horizon : N+1≤T),
    ∀ s, s<N →
      Step (phase s) (rowOf w z x v k s) (rowOf w z x v k (s+1)) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.witness_steps_on_prefix

example :
    ∀ (T : Nat) (w z x b v k : Nat → Nat)
    (_h : ReferenceFourthWitness T w z x b v k)
    (_hterminal : Valid (phase T) (rowOf w z x v k T)),
    ∀ s, s<T →
      Step (phase s) (rowOf w z x v k s) (rowOf w z x v k (s+1)) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.witness_steps_with_terminal_valid

example :
    ∀ (T N : Nat) (w z x b : Nat → Nat)
    (_h : ProjectedFourthUpTo T uniform w z x b)
    (_horizon : N+1≤T),
    ∃ v k : Nat → Nat,
      ReferenceFourthWitness T w z x b v k ∧
      ∀ s, s<N →
        Step (phase s) (rowOf w z x v k s) (rowOf w z x v k (s+1)) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.projected_prefix_same_witnesses

example :
    FourthProjected true 2 0 0 8 2 0 0 0 8 10 ∧
    Valid (phase 0) diagnosticSource ∧
    ¬ Valid (phase 1) diagnosticTarget ∧
    ¬ Step (phase 0) diagnosticSource diagnosticTarget :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.projected_terminal_counterexample

example :
    ∀ (v k : Nat),
    ¬ Valid (phase 1) (⟨0,8,10,v,k⟩ : Row) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.diagnostic_no_valid_terminal_port

example :
    ReferenceFourthWitness 1 diagnosticW diagnosticZ diagnosticX
      diagnosticB diagnosticV diagnosticK :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.diagnostic_full_witness

example :
    ProjectedFourthUpTo 1 uniform diagnosticW diagnosticZ diagnosticX diagnosticB ∧
    ∀ v k : Nat, ¬ Valid (phase 1) (⟨0,8,10,v,k⟩ : Row) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalBridge.one_edge_projected_has_invalid_terminal

#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.projected_iff_same_witnesses
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.witness_source_valid
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.witness_step_of_target_valid
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.witness_steps_on_prefix
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.witness_steps_with_terminal_valid
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.projected_prefix_same_witnesses
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.projected_terminal_counterexample
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.diagnostic_no_valid_terminal_port
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.diagnostic_full_witness
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalBridge.one_edge_projected_has_invalid_terminal
end UniformSixRelaxationProbe.StationaryFourthTerminalBridge
