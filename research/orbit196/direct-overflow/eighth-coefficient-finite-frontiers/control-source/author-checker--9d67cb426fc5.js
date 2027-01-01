return function check(I,H){
 const tests=[],failures=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const test=(name,value)=>{tests.push({name,pass:!!value});if(!value)failures.push(name);};
 const B=I.build,S=B.source,F=B.full,A=B.imported,C=JSON.parse(B.contracts),P=JSON.parse(I.plan),parents=B.parent_plans.map(JSON.parse),T=P.targets[0],ns=T.module.slice(5);
 for(const k of ["source","full","imported","contracts"])test("pin:"+k,eq(H.pin(B[k]),I.expected[k]));
 test("pin:plan",eq(H.pin(I.plan),I.expected.plan));
 test("pin:builder",eq(H.pin(I.builder),I.expected.planBuilder));
 test("plan:whole-reproduction",eq((new Function(I.builder))()(B,H),P));
 test("source:unsafe-free",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S)));
 test("source:no-new-finite-work",!S.includes("decide +kernel")&&!S.includes("fastPrefixPredecessors")&&!S.includes("liftCandidates")&&!S.includes("propagate"));
 test("source:only-three-draft-binder-changes",S===I.draft_source.replace("with first | second | excluded","with keptOne | keptTwo | excluded").replace("Or.inl first","Or.inl keptOne").replace("Or.inr second","Or.inr keptTwo"));
 test("source:exact-imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),parents.map(p=>p.targets[0].module)));
 test("source:complete-same-history-conjunct",C[1].body==="G47ThreeParentHistoryAt t n H J d h j ∧\n  wordPrefix (columnSum j J) 7 ∈ TwoJHeads");
 test("source:two-exact-heads",C[0].body==="[[14,2,8,18,8,18,6],[14,2,8,18,8,18,15]]");
 const oldWrapper=parents[0].targets[0].contracts.at(-1).header;
 test("wrapper:entire-old-interface",C[3].header===oldWrapper.replace("G47ThreeParentHistoryAt","G47TwoParentHistoryAt"));
 test("source:same-history-return",S.includes("exact ⟨history,remaining⟩"));
 test("source:same-J-clock-map",S.includes("(t-2) J j canJ excluded jSeven jEight"));
 test("source:reuses-existing-three-theorem",S.includes("COneAOneG47ThreeParents.actual_g47_paired_three_parents"));
 test("source:retained-forward-fields",S.includes("rEight,pSeven,pEight,cutNine,rCases⟩"));
 test("source:no-new-factory",!S.includes("previous_columns")&&!S.includes("previous_raw"));
 test("source:exact-list-tail-normalization",(S.match(/List\.not_mem_nil,or_false/g)||[]).length===3);
 test("source:complete-state-destructure",S.includes("jSixCuts,jSeven,jEight,hSeven,hEight")&&S.includes("gLowSeven,gLowEight,gLowNine,gFarSeven,gFarEight"));
 for(const c of C){const local=c.name.slice(ns.length+1);
   test("public:source:"+local,S.includes((c.kind==="definition"?"def ":"theorem ")+local));
   if(c.kind==="definition"){test("public:body:"+local,S.includes(c.header+" :=\n  "+c.body));test("audit:whole-body:"+local,F.includes(c.body));}
   else{test("public:type:"+local,S.includes(c.header+" := by"));test("audit:whole-type:"+local,F.includes("example "+c.header+" :="));test("audit:application:"+local,F.includes(c.name+"\n    "+c.arguments));}
   test("query:source:"+local,S.includes("#print axioms "+local));
   test("query:import-check:"+local,A.includes("#check "+c.name));
   test("query:import-axioms:"+local,A.includes("#print axioms "+c.name));
   test("query:full:"+local,F.includes("#print axioms "+c.name));
 }
 test("events:source4",(S.match(/^#print axioms /gm)||[]).length===4);
 test("events:import8",(A.match(/^#(?:check|print axioms) /gm)||[]).length===8);
 test("events:full4",(F.match(/^#print axioms /gm)||[]).length===4);
 test("events:ordered",eq(P.ordered_native_events,[4,0,8,4]));
 test("cap:exact-public-type",I.parents.cap_source.includes("(one : columnSum d n 7=1) (nine : columnSum d n 8=9) : False"));
 test("history:old-full-body-present",I.parents.three_source.includes("G47PairedHistoryAt t n H J d h j ∧"));
 const qualified=B.qualified_rows.map(JSON.parse),promoted=new Set(qualified.map(r=>r.module));
 for(let i=0;i<qualified.length;i++){
  const r=qualified[i],old=parents[0].pending_providers[r.module];
  for(const k of ["module","imports","source","audit","imported_audit","query_names","contracts","theorem_endpoints","definition_endpoints","full_theorem_count","predicate_bodies"])test("promotion:"+i+":"+k,eq(old[k],r[k]));
  test("promotion:literal-qualified:"+i,eq(P.providers[r.module],r));
  test("promotion:removed-pending:"+i,!P.pending_providers[r.module]);
  test("promotion:original-four-gates:"+i,r.status==="LEAN_VERIFIED_ORIGINAL_ACCEPTED_OBJECT_COPY_ONLY"&&r.authority.run_id===53031160724&&r.authority.job_id===164207650509);
  test("promotion:exact-custody:"+i,r.authority.custody_adoption.git_blob==="7911fe23f8a944a173bccb5c4899324a9c281318");
  test("promotion:no-provider-replay:"+i,r.authority.provider_replay_allowed===false&&!!r.object.git_blob);
 }
 const original={};let overlaps=0;
 for(const parent of parents){
  for(const [m,r]of Object.entries(parent.providers)){
   if(original[m]){overlaps++;test("provider-overlap:"+m,eq(original[m],r));}else original[m]=r;
  }
  for(const [m,r]of Object.entries(parent.pending_providers))if(!promoted.has(m))test("literal-pending:"+m,eq(P.pending_providers[m],r));
  for(const r of parent.targets)test("literal-parent-target:"+r.module,eq(P.pending_providers[r.module],r));
 }
 test("provider-overlap:85",overlaps===85);
 for(const [m,r]of Object.entries(original))test("literal-original:"+m,eq(P.providers[m],r));
 test("partition:87/5/1",P.provider_count===87&&P.pending_provider_count===5&&P.target_count===1);
 test("partition:83/4",P.original_provider_count===83&&P.accepted_followon_provider_count===4);
 const all={...P.providers,...P.pending_providers,[T.module]:T};
 for(const [m,r]of Object.entries(all))test("graph:imports:"+m,eq(P.graph[m],r.imports));
 test("graph:93/163",P.node_count===93&&P.reachable_node_count===93&&P.project_import_edges===163);
 const order=new Map(P.topological_order.map((m,i)=>[m,i]));
 test("graph:topological",Object.keys(all).every(m=>P.graph[m].every(d=>!all[d]||order.get(d)<order.get(m))));
 test("qualification:source-only",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 test("qualification:no-execution",["native_actions","provider_replays","object_acquisitions","new_inverse_values","new_pruning_rounds","boundary_evaluations"].every(k=>P[k]===0));
 return{schema:"p196-g47-two-author-result-v1",status:failures.length?"FAIL_SOURCE_API_REVIEW":"PASS_SOURCE_API_REVIEW",checks:tests.length,failed:failures.length,failures,details:tests,qualification:I.qualification};
};
