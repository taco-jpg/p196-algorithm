import P196.W20ScalarT240.Terminal22Selected16FreshResidual24Step

namespace W20ScalarT240.Terminal22Selected16FreshResidual24Obstruction
open ExceptionalPrefix PrefixTreeMembership PrefixTreeForest
open PrefixTreeMixedDepth
open ActualGuardedTripleForests Terminal22Preimage171Earlier Terminal22Selected220Early
open Terminal22Selected16FreshResidual24Step
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def witnessSource : List Nat := [14,3,18,1,4,7,12,15,7,18,2,18,9,0,3]
def witnessInlet : Fin 2 := ⟨0, by decide⟩

theorem witness_source_mem : witnessSource ∈ Terminal22Selected16FreshPhase23Code1Residual.residual24Rows := by
  decide +kernel

theorem witness_target_exact : ((partialRaw 24 witnessSource witnessInlet.val).drop (advance 24))=[8,12,10,5,11,10,9,13,16,11,11,8,10,3] := by
  decide +kernel

theorem witness_facts :
    gateThree 0 witnessSource witnessInlet.val=true ∧
    partialEdgeB 24 witnessSource ((partialRaw 24 witnessSource witnessInlet.val).drop (advance 24)) witnessInlet.val=true ∧
    oneGuard 25 (trimLast (trimLast ((partialRaw 24 witnessSource witnessInlet.val).drop (advance 24))))=true ∧
    (forestContains (trimLast (trimLast ((partialRaw 24 witnessSource witnessInlet.val).drop (advance 24)))) Terminal22Preimage171Earlier.oneTree25 ||
      forestContains (trimLast ((partialRaw 24 witnessSource witnessInlet.val).drop (advance 24))) Terminal22Preimage171Earlier.twoTree25 ||
      forestContains ((partialRaw 24 witnessSource witnessInlet.val).drop (advance 24)) (.leaf Terminal22Selected16Fresh.fresh25Tree))=false := by
  decide +kernel

theorem certificate_impossible : ¬ Certificate := by
  intro h
  have implication := of_decide_eq_true
    (List.all_eq_true.mp (h witnessInlet) witnessSource witness_source_mem)
  have membership := implication witness_facts.1 witness_facts.2.1 witness_facts.2.2.1
  rw [witness_facts.2.2.2] at membership
  cases membership

#print axioms witness_source_mem
#print axioms witness_target_exact
#print axioms witness_facts
#print axioms certificate_impossible
end W20ScalarT240.Terminal22Selected16FreshResidual24Obstruction
