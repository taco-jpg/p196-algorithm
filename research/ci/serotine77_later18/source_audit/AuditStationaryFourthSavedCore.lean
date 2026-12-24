import P196.UniformSixRelaxationProbe.StationaryFourthSavedCore

namespace UniformSixRelaxationProbe.StationaryFourthSavedCore
open StationaryTripleCycle StationaryTripleProjection StationaryGraphCertificate
open StationaryTripleRankData StationaryTripleTailBridge
open StationaryFourthStream StationaryFourthTerminalBridge StationaryFourthTerminalCore

set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (T : Nat) (w z x b v k : Nat → Nat)
    (_h : ReferenceFourthWitness T w z x b v k)
    (_hterminal : Valid (phase T) (rowOf w z x v k T))
    (t : Nat) (_left : 2≤t) (_right : t+6≤T),
    ∃ j : Fin coreCount,
      coreId j=encode (phase t) (observedVertex w z x b t) :=
  UniformSixRelaxationProbe.StationaryFourthSavedCore.witness_in_saved_core_with_terminal_valid

example :
    ∀ (T : Nat) (w z x b : Nat → Nat)
    (_h : ProjectedFourthUpTo T uniform w z x b),
    ∃ v k : Nat → Nat,
      ReferenceFourthWitness T w z x b v k ∧
      ∀ t, 2≤t → t+7≤T →
        ∃ j : Fin coreCount,
          coreId j=encode (phase t) (observedVertex w z x b t) :=
  UniformSixRelaxationProbe.StationaryFourthSavedCore.projected_fourth_witnesses_in_saved_core

example :
    ∀ (d : StationaryFourthFinite.Observed) (T : Nat)
    (_hu : ∀ s, s<T → d.u s=uniform s)
    (_hcheck : StationaryFourthFinite.check d T=true),
    ∃ v k : Nat → Nat,
      ReferenceFourthWitness T d.w d.z d.x d.b v k ∧
      ∀ t, 2≤t → t+7≤T →
        ∃ j : Fin coreCount,
          coreId j=encode (phase t) (observedVertex d.w d.z d.x d.b t) :=
  UniformSixRelaxationProbe.StationaryFourthSavedCore.checked_fourth_witnesses_in_saved_core

example :
    ∀ (d : StationaryFourthFinite.Observed) (T : Nat)
    (_hu : ∀ s, s<T → d.u s=uniform s)
    (_hcheck : StationaryFourthFinite.check d T=true)
    (t : Nat) (_left : 2≤t) (_right : t+7≤T),
    ∃ j : Fin coreCount,
      coreId j=encode (phase t) (observedVertex d.w d.z d.x d.b t) :=
  UniformSixRelaxationProbe.StationaryFourthSavedCore.checked_fourth_in_saved_core

#print axioms UniformSixRelaxationProbe.StationaryFourthSavedCore.witness_in_saved_core_with_terminal_valid
#print axioms UniformSixRelaxationProbe.StationaryFourthSavedCore.projected_fourth_witnesses_in_saved_core
#print axioms UniformSixRelaxationProbe.StationaryFourthSavedCore.checked_fourth_witnesses_in_saved_core
#print axioms UniformSixRelaxationProbe.StationaryFourthSavedCore.checked_fourth_in_saved_core
end UniformSixRelaxationProbe.StationaryFourthSavedCore
