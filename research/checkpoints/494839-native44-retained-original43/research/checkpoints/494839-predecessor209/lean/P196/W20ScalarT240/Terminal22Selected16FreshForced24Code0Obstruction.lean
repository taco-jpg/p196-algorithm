import P196.W20ScalarT240.Terminal22Selected16FreshForced24Code0Step

namespace W20ScalarT240.Terminal22Selected16FreshForced24Code0Obstruction
open ExceptionalPrefix PrefixTreeMembership PrefixTreeForest
open PrefixTreeMixedDepth
open ActualGuardedTripleForests Terminal22Preimage171Earlier Terminal22Selected220Early
open Terminal22Selected16FreshForced24Code0Step
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The first complete saved uncovered case from original forced24-code0-to25-01.
This refutes only the proposed local three-provider Certificate. It supplies
neither an actual cap nor a counterexample to P196. Native verification pending. -/
def witnessSource : List Nat := [14,3,18,1,4,7,12,15,7,18,2,9,1,0,10]
def witnessInlet : Fin 2 := ⟨0, by decide⟩

theorem witness_source_mem : witnessSource ∈ Terminal22Selected16Fresh.forced24_0At := by
  decide +kernel

theorem witness_target_exact : ((partialRaw 24 witnessSource witnessInlet.val).drop (advance 24))=[8,12,10,5,11,10,9,13,16,11,11,10,1,1] := by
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
end W20ScalarT240.Terminal22Selected16FreshForced24Code0Obstruction
