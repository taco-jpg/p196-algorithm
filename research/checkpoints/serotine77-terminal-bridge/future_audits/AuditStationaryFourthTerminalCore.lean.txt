import P196.UniformSixRelaxationProbe.StationaryFourthTerminalCore

namespace UniformSixRelaxationProbe.StationaryFourthTerminalCore
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryTripleRankChecks
open StationaryFourthStream StationaryFourthTerminalBridge

set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (t : Nat) (ht : t≤T),
    project (rowOf w z x v k t)=observedVertex w z x b t :=
  UniformSixRelaxationProbe.StationaryFourthTerminalCore.project_row_of_witness

example :
    ∀ (hchecked : ∀ u : Fin count, rowCheck u.val=true)
    (hleftRank : ∀ u : Fin count, removedOut u=false → rank u≤2)
    (hrightRank : ∀ u : Fin count, removedOut u=true → rank u≤6)
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (hterminal : Valid (phase T) (rowOf w z x v k T))
    (t : Nat) (left : 2≤t) (right : t+6≤T),
    ∃ j : Fin coreCount,
      coreId j=encode (phase t) (observedVertex w z x b t) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalCore.witness_core_id_with_terminal_valid

example :
    ∀ (hchecked : ∀ u : Fin count, rowCheck u.val=true)
    (hleftRank : ∀ u : Fin count, removedOut u=false → rank u≤2)
    (hrightRank : ∀ u : Fin count, removedOut u=true → rank u≤6)
    (T : Nat) (w z x b v k : Nat → Nat)
    (h : ReferenceFourthWitness T w z x b v k)
    (t : Nat) (left : 2≤t) (right : t+7≤T),
    ∃ j : Fin coreCount,
      coreId j=encode (phase t) (observedVertex w z x b t) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalCore.witness_core_id_before_terminal

example :
    ∀ (hchecked : ∀ u : Fin count, rowCheck u.val=true)
    (hleftRank : ∀ u : Fin count, removedOut u=false → rank u≤2)
    (hrightRank : ∀ u : Fin count, removedOut u=true → rank u≤6)
    (T : Nat) (w z x b : Nat → Nat)
    (h : ProjectedFourthUpTo T uniform w z x b),
    ∃ v k : Nat → Nat,
      ReferenceFourthWitness T w z x b v k ∧
      ∀ t, 2≤t → t+7≤T →
        ∃ j : Fin coreCount,
          coreId j=encode (phase t) (observedVertex w z x b t) :=
  UniformSixRelaxationProbe.StationaryFourthTerminalCore.projected_witnesses_in_saved_core

#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalCore.project_row_of_witness
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalCore.witness_core_id_with_terminal_valid
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalCore.witness_core_id_before_terminal
#print axioms UniformSixRelaxationProbe.StationaryFourthTerminalCore.projected_witnesses_in_saved_core
end UniformSixRelaxationProbe.StationaryFourthTerminalCore
