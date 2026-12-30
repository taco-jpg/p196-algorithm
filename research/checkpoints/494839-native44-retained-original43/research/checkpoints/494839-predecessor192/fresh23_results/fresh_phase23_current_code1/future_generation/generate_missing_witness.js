function generateFreshPhase23MissingWitness(input,result) {
 const require=(v,m)=>{if(!v)throw Error(m)};
 require(result.outcome==="COMPLETE"&&result.claim_holds===false&&result.counts.obligations===2966,"complete negative implication result required");
 require(result.missing_target_ordinals.length>0,"explicit missing target required");
 const ordinal=result.missing_target_ordinals[0],t=result.traces[ordinal];
 require(t.ordinal===ordinal&&t.antecedent===true&&t.implication===false,"saved first missing witness");
 require(JSON.stringify(t.source)===JSON.stringify(input.source_rows[t.source_index])&&[0,1].includes(t.inward),"exact source/inlet identity");
 const ns="W20ScalarT240.Terminal22Selected16FreshPhase23Code1Obstruction";
 const source=`import P196.W20ScalarT240.Terminal22Selected16FreshPhase23Code1Step

namespace ${ns}
open ExceptionalPrefix PrefixTreeMembership PrefixTreeForest PrefixTreeMixedDepth
open ActualGuardedTripleForests Terminal22Preimage171Earlier Terminal22Selected220Early
open Terminal22Selected16FreshPhase23Code1Step
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def witnessSource : List Nat := [${t.source.join(",")}]
def witnessInlet : Fin 2 := ⟨${t.inward}, by decide⟩

theorem witness_source_mem :
    witnessSource ∈ Terminal22Selected16Fresh.forced23_1At := by
  decide +kernel

theorem witness_target_exact :
    (partialRaw 23 witnessSource witnessInlet.val).drop (advance 23) =
      [${t.target.join(",")}] := by
  decide +kernel

theorem witness_facts :
    gateThree 1 witnessSource witnessInlet.val=true ∧
    partialEdgeB 23 witnessSource
      ((partialRaw 23 witnessSource witnessInlet.val).drop (advance 23))
      witnessInlet.val=true ∧
    oneGuard 24 (trimLast (trimLast
      ((partialRaw 23 witnessSource witnessInlet.val).drop (advance 23))))=true ∧
    (forestContains (trimLast (trimLast
        ((partialRaw 23 witnessSource witnessInlet.val).drop (advance 23))))
        Terminal22Preimage171Earlier.oneTree24 ||
      forestContains (trimLast
        ((partialRaw 23 witnessSource witnessInlet.val).drop (advance 23)))
        Terminal22Preimage171Earlier.twoTree24 ||
      forestContains
        ((partialRaw 23 witnessSource witnessInlet.val).drop (advance 23))
        (.leaf Terminal22Selected16Fresh.forced24_0Tree))=false := by
  decide +kernel

/-- This refutes the proposed broad finite implication only.
It asserts neither an actual cap witness nor an original-root conclusion. -/
theorem certificate_impossible : ¬ Certificate := by
  intro h
  have implication := of_decide_eq_true
    (List.all_eq_true.mp (h witnessInlet) witnessSource witness_source_mem)
  have membership := implication witness_facts.1 witness_facts.2.1
    witness_facts.2.2.1
  rw [witness_facts.2.2.2] at membership
  cases membership

#print axioms witness_source_mem
#print axioms witness_target_exact
#print axioms witness_facts
#print axioms certificate_impossible
end ${ns}
`;
 return {module:"P196.W20ScalarT240.Terminal22Selected16FreshPhase23Code1Obstruction",
 path:"source/P196/W20ScalarT240/Terminal22Selected16FreshPhase23Code1Obstruction.lean.txt",text:source,
 original_trace_ordinal:ordinal,source_index:t.source_index,complete_missing_target_ordinals:result.missing_target_ordinals,
 status:"SOURCE_ONLY_NOT_INVOKED",qualification:"Only one exact source witness is needed to refute Certificate; every missing target remains retained in the unchanged original trace. No actual-cap existence or root exclusion is asserted."};
}
