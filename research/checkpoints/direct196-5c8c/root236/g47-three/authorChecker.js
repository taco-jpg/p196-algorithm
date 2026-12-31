return function check(I,H){
 const checks=[],failures=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const test=(name,value)=>{checks.push({name,pass:!!value});if(!value)failures.push(name);};
 const C=I.current,P=I.parents,S=C.source,F=C.full,A=C.imported;
 const plan=JSON.parse(C.plan),contracts=JSON.parse(C.contracts);
 for(const k of ["source","full","imported","contracts","plan"])test("pin:"+k,eq(H.pin(C[k]),I.expected[k]));
 test("pin:builder",eq(H.pin(I.builder),I.expected.builder));
 const parents=[P.same_plan,P.finite_plan,P.cap_plan].map(JSON.parse);
 const rebuilt=(new Function(I.builder))()({parent_plans:[P.same_plan,P.finite_plan,P.cap_plan],source:S,full:F,imported:A,contracts:C.contracts},H);
 test("whole:plan-reproduction",eq(rebuilt,plan));
 const target=plan.targets[0],module=target.module,ns=module.slice(5);
 test("source:module-end",S.endsWith("end "+ns+"\n"));
 test("source:exact-three-imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),parents.map(p=>p.targets[0].module)));
 test("source:unsafe-free",!(/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(S)));
 test("source:no-new-finite-certificate",!S.includes("decide +kernel")&&!S.includes("liftCandidates")&&!S.includes("propagate"));
 test("contracts:four-public",contracts.length===4&&target.full_theorem_count===2&&target.predicate_bodies===2);
 for(const c of contracts){
   const local=c.name.slice(ns.length+1);
   test("source:header:"+local,S.includes((c.kind==="definition"?"def ":"theorem ")+local+(c.header.startsWith(":")?" ":"\n    ")+c.header)||
     S.includes((c.kind==="definition"?"def ":"theorem ")+local+" "+c.header));
   if(c.kind==="definition"){
     test("source:body:"+local,S.includes(c.header+" :=\n  "+c.body));
     test("full:body:"+local,F.includes(c.body));
   }else{
     test("full:type:"+local,F.includes("example "+c.header+" :="));
     test("full:application:"+local,F.includes(c.name+"\n    "+c.arguments));
   }
   test("source:query:"+local,S.includes("#print axioms "+local));
   test("import:check:"+local,A.includes("#check "+c.name));
   test("import:axioms:"+local,A.includes("#print axioms "+c.name));
   test("full:axioms:"+local,F.includes("#print axioms "+c.name));
 }
 test("events:source4",(S.match(/^#print axioms /gm)||[]).length===4);
 test("events:import8",(A.match(/^#(?:check|print axioms) /gm)||[]).length===8);
 test("events:full4",(F.match(/^#print axioms /gm)||[]).length===4);
 test("events:contract",eq(plan.ordered_native_events,[4,0,8,4]));
 const old=parents[0].targets[0].contracts.at(-1).header;
 test("wrapper:entire-old-interface",I.contracts.wrapper_header===old.replace("G47PairedHistoryAt t n H J d h j","G47ThreeParentHistoryAt t n H J d h j"));
 test("state:complete-old-state-conjunct",I.contracts.state_body.startsWith("G47PairedHistoryAt t n H J d h j ∧\n"));
 test("state:supplied-witnesses-retained",S.includes("have retained := history")&&S.includes("exact ⟨history,remaining,memberJ"));
 const fields=["canG","canH","canJ","nextH","nextJ","mapH","mapJ","headG","room","clock","headH","zeroH","exactH","oneJ","exactJ","j0","jSixCuts","jSeven","jEight","hSeven","hEight","gSeven","gEight","low7H","far7H","low8H","far8H","low9H","far9H","jLowEight","jFarSeven","jFarEight","jLowNine","jFarNine","gLowSeven","gLowEight","gLowNine","gFarSeven","gFarEight"];
 const destruct=S.match(/rcases retained with\s*⟨([\s\S]*?)⟩/);
 test("state:39-field-destructure",!!destruct&&eq(destruct[1].replace(/\s/g,"").split(","),fields));
 test("state:three-new-canonical-rows",[3,4,5].every(t=>I.contracts.state_body.includes("Canonical (orbit 196 (t-"+t+"))")));
 for(const [name,width,age]of [["a","A",3],["b","B",4],["c","C",5]]){
   test("state:canonical:"+name,I.contracts.state_body.includes("Canonical (orbit 196 (t-"+age+")) "+name+" "+width));
 }
 test("state:three-exact-maps",(I.contracts.state_body.match(/nextColumns/g)||[]).length===3);
 test("state:three-width-relations",I.contracts.state_body.includes("J≤A+1 ∧ A≤B+1 ∧ B≤C+1"));
 test("state:three-actual-factories",(S.match(/reuseG47SelectLower\[previous_filtered\] /g)||[]).length===3);
 test("state:clock-subtractions",[["2","3"],["3","4"],["4","5"]].every(([a,b])=>S.includes("show t-"+a+"-1=t-"+b+" by omega")));
 test("state:first-membership-original",S.includes("actual_mem_prefixPredecessors (columnSum j J) J 7"));
 test("state:first-membership-same-map",S.includes("(nextColumns (columnSum j J) J) (columnSum h H) H 7 (by omega) mapJ"));
 test("state:clock2-same-J",S.includes("(t-2) J j canJ (by omega)"));
 test("state:four-head-certificate",S.includes("memberJ linkA linkB linkC"));
 test("state:one-head-removed",S.includes("(t-2) J j canJ bad) jSeven"));
 test("state:all-three-retained",I.contracts.live_body===parents[1].targets[0].contracts[0].body.replace("[[14,2,8,9,8,9,6],\n   ","["));
 test("source:list-tail-normalization",(S.match(/List\.not_mem_nil,or_false/g)||[]).length===4);
 test("source:wrapper-literal-old-call",S.includes("actual_g47_paired_successor\n      t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ\n      adR adP zeroR zeroP mapG mapR mapP cut nine"));
 const filter=parents[1].targets[0].contracts.find(c=>c.name.endsWith(".filteredPredecessors")).body;
 test("private:filter-definitional-identity",P.lower_source.includes(":=\n  "+filter));
 test("private:previous-filtered-exists",P.lower_source.includes("private theorem previous_filtered"));
 test("private:original-prefix-congr",P.original_previous.includes("private theorem prefix_congr"));
 test("private:original-take-prefix",P.original_previous.includes("private theorem take_prefix"));
 test("original:actual-prefix-api",P.original_actual_prefix.includes("theorem actual_mem_prefixPredecessors (q : Nat → Nat) (L k : Nat)"));
 test("accepted:clock2-api",P.accepted_clock_two.includes("theorem actual_prefix_mem_from_two"));
 test("private:correct-supplier",S.includes("let supplier := `P196.Direct196Overflow.COneAOneG42G47EighthLower"));
 test("cap:current-mem-nil-source",parents[2].targets[0].source.git_blob==="aaa7ab06133679fb256099f5fc4a21eb1324c5bd");
 test("cap:unchanged-no-caller-width-clock",parents[2].targets[0].contracts[0].arguments==="t n d can head");
 const seen={};let overlap=0;
 for(const parent of parents){
   for(const [m,r]of Object.entries(parent.providers)){
     if(seen[m]){overlap++;test("overlap:"+overlap+":"+m,eq(seen[m],r));}
     else seen[m]=r;
   }
   for(const [m,r]of Object.entries(parent.pending_providers))test("literal-pending:"+m,eq(plan.pending_providers[m],r));
   for(const r of parent.targets)test("literal-promoted-target:"+r.module,eq(plan.pending_providers[r.module],r));
 }
 test("providers:100-literal-overlaps",overlap===100);
 test("providers:85-qualified",Object.keys(plan.providers).length===85);
 test("providers:83-original-2-accepted",plan.original_provider_count===83&&plan.accepted_followon_provider_count===2);
 test("providers:five-pending",Object.keys(plan.pending_providers).length===5);
 for(const [m,r]of Object.entries(seen))test("literal-provider:"+m,eq(plan.providers[m],r));
 const all={...plan.providers,...plan.pending_providers,[module]:target},names=Object.keys(all);
 test("graph:91nodes",names.length===91&&plan.node_count===91);
 for(const m of names)test("graph:literal-imports:"+m,eq(plan.graph[m],all[m].imports));
 test("graph:159edges",Object.values(plan.graph).reduce((n,ds)=>n+ds.filter(d=>all[d]).length,0)===159);
 test("graph:all91reachable",plan.reachable_node_count===91&&plan.topological_order.length===91);
 const order=new Map(plan.topological_order.map((m,i)=>[m,i]));
 test("graph:topological",names.every(m=>plan.graph[m].every(d=>!all[d]||order.get(d)<order.get(m))));
 test("qualification:source-only",plan.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
 test("qualification:zero-execution",["native_actions","provider_replays","object_acquisitions","new_inverse_values","boundary_kernel_evaluations","new_pruning_rounds"].every(k=>plan[k]===0));
 return {schema:"p196-g47-three-author-result-v1",status:failures.length?"FAIL_SOURCE_API_REVIEW":"PASS_SOURCE_API_REVIEW",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,details:checks,qualification:I.qualification};
};
