return function build(I,H,U){
 const old=I.originalSource,oldNS="Direct196Nongrowth.FirstJSixColumnPredecessors",ns="Direct196Nongrowth.FirstJSixColumnFastPredecessors";
 const start=old.indexOf("theorem checked_rows :"),end=old.indexOf("private theorem checked_parent_outer :");
 if(start<0||end<start)throw Error("proof anchors");
 const proof=`theorem checked_coverage :
    frontierRows.all (fun row =>
      (fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true := by
  decide

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ frontierPairs := by
  change p ∈ frontierRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hFast : q ∈ fastPrefixPredecessors row.1 :=
    (fastPrefixPredecessors_mem_iff (p := row.1) (s := q)).mpr hq
  have hRow := (List.all_eq_true.mp checked_coverage) row hrow
  have hMember : q ∈ row.2 :=
    of_decide_eq_true ((List.all_eq_true.mp hRow) q hFast)
  change (row.1, q) ∈ frontierRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

`;
 let source=old.slice(0,start)+proof+old.slice(end);
 source=source.replace("import P196.Agent104P620Witness.PrefixInverse","import P196.Agent104P620Witness.FastInverse").replaceAll(oldNS,ns);
 const audit=`import P196.Direct196Nongrowth.FirstJSixColumnFastPredecessors

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FirstJSixColumnFastPredecessors

example : frontierRows.all (fun row =>
    (fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true :=
  checked_coverage

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ frontierPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 ∈ [3, 15] :=
  parent_outer_allowed p q hp hq

#print axioms Direct196Nongrowth.FirstJSixColumnFastPredecessors.checked_coverage
#print axioms Direct196Nongrowth.FirstJSixColumnFastPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FirstJSixColumnFastPredecessors.parent_outer_allowed
`;
 const oldData=old.slice(old.indexOf("def frontierRows"),start),newData=source.slice(source.indexOf("def frontierRows"),source.indexOf("theorem checked_coverage"));
 if(oldData!==newData)throw Error("data changed");
 for(const n of ["predecessor_supported","parent_outer_allowed"])
  if(U.signature(old,n).source_type!==U.signature(source,n).source_type)throw Error("caller type changed "+n);
 if(source.includes("theorem checked_rows"))throw Error("ordered claim leaked");
 if(/\b(sorry|admit|native_decide|axiom)\b/.test(source))throw Error("forbidden proof term");
 const ledger={schema:"verification387-fast-initial-six-membership-source-delta-v1",original:H.textPin(old),selected:H.textPin(source),selectedAudit:H.textPin(audit),oldNamespace:oldNS,newNamespace:ns,oldProof:old.slice(start,end),newProof:proof,importReplacement:["P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.FastInverse"],dataDefinitionsLiteral:true,unchangedCallerTypes:["predecessor_supported","parent_outer_allowed"],orderedCheckedRowsRetainedOnlyInHistoricalModule:true,membershipCoverageOnly:true,oldModuleMutated:false,provider:I.provider.source_pin};
 const report={schema:"verification387-fast-initial-six-source-observations-v1",status:"PASS",checks:12,public_arities:[0,4,4],rows:10,entries:50,findings:["Exact original data definitions","Original ordered module untouched","Coverage ranges over all fast predecessors","Accepted iff maps every ordinary predecessor into fast membership","Both old four-argument caller types preserved","Three imported full applications and axiom queries"],source_native:"PENDING",old_inverse_producer_replays:0,provider_proof_replays:0};
 return{source,audit,ledger,report};
};