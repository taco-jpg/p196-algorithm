return function check(I,H,caches){
 const tests=[],failures=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const test=(name,value)=>{tests.push({name,pass:!!value});if(!value)failures.push(name);};
 const S=I.current.source,F=I.current.full,A=I.current.imported;
 const P=JSON.parse(I.current.plan),old=JSON.parse(I.parents.first_cap_plan),slice=JSON.parse(I.current.slice),C=JSON.parse(I.current.contracts)[0],T=P.targets[0];
 for(const [k,v]of Object.entries(I.current))test("pin:"+k,eq(H.pin(v),I.refs.current[k]));
 test("pin:factory-source",eq(H.pin(I.parents.first_cap_source),I.refs.first_cap_source));
 test("pin:factory-plan",eq(H.pin(I.parents.first_cap_plan),I.refs.first_cap_plan));
 test("pin:lift",eq(H.pin(I.parents.lift_source),I.refs.lift_source));
 for(const [sha,pin]of Object.entries(I.refs.original_caches))test("original-cache:"+sha,eq(H.pin(caches[sha]),pin));
 const rawHeads=[[14,11,17,18,8,9,6],[7,5,18,18,13,14,2],[3,12,18,18,16,6,11]];
 const rawParents=[[7,5,18,18,13,14,2],[3,12,18,18,16,6,11],[12,18,18,18,16,9,1]];
 test("slice:three-complete-rows",slice.rows.length===3);
 for(let i=0;i<3;i++){
  const row=slice.rows[i],original=JSON.parse(caches[row.source]).added[row.local_index];
  test("raw:whole-record:"+i,eq(original,row.record));
  test("raw:head:"+i,eq(row.record.word,rawHeads[i]));
  test("raw:singleton:"+i,eq(row.record.all,[rawParents[i]]));
  test("raw:no-blocked-loss:"+i,row.record.blocked.length===0&&eq(row.record.edges,row.record.all));
  const lhs="fastPrefixPredecessors ["+rawHeads[i].join(",")+"]";
  const rhs="[["+rawParents[i].join(",")+"]]";
  test("source:raw-equation:"+i,S.includes(lhs+" =\n      "+rhs));
 }
 test("source:only-three-new-equations",(S.match(/fastPrefixPredecessors \[/g)||[]).length===3);
 test("source:ordinary-kernel",S.includes("decide +kernel")&&!S.includes("native_decide"));
 test("source:unsafe-free",!(/\b(sorry|admit|axiom|unsafe)\b/.test(S)));
 test("source:no-filter-or-mask-premise",!S.includes("Agent124.")&&!S.includes("liftCandidates")&&!S.includes("propagate"));
 test("source:correct-imports",eq([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[old.targets[0].module,I.parents.lift_row.module]));
 test("source:public-header",S.includes("theorem actual_last_live_eighth_ninth_impossible\n    "+C.header+" := by"));
 test("full:complete-header",F.includes("example "+C.header+" :=\n  "+C.name+" "+C.arguments));
 test("public:no-extra-room-clock",C.arguments==="t n d can head one nine");
 test("public:exact-head",C.header.includes("[14,11,17,18,8,9,6]"));
 test("public:both-later-coordinates",C.header.includes("(one : columnSum d n 7=1) (nine : columnSum d n 8=9) : False"));
 test("events:source1",(S.match(/^#print axioms /gm)||[]).length===1);
 test("events:import2",(A.match(/^#(?:check|print axioms) /gm)||[]).length===2);
 test("events:full1",(F.match(/^#print axioms /gm)||[]).length===1);
 test("events:ordered",eq(P.ordered_native_events,[1,0,2,1]));
 test("factory:exact-private-api",I.parents.first_cap_source.includes("private theorem previous_raw"));
 test("factory:three-same-uses",(S.match(/reuseG47LastFactory\[previous_raw\]/g)||[]).length===3);
 test("factory:source-selected",old.targets[0].source.git_blob==="aaa7ab06133679fb256099f5fc4a21eb1324c5bd");
 test("lift:actual-private-api",I.parents.lift_source.includes("private theorem growing_emission"));
 test("lift:two-exact-calls",(S.match(/reuseG47LastLift\[growing_emission\]/g)||[]).length===2);
 test("width:original-numeric",S.includes("DecimalWidthGrowth.numeric196_width_bounds t"));
 test("width:canonical-unique",S.includes("SevenColumnKernel.PalindromeBridge.canonical_unique can canU"));
 test("width:10/13-derived",S.includes("have room : 10≤n")&&S.includes("have clock : 13≤t := by omega"));
 test("width:all-short-widths",S.includes("n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9"));
 test("width:same-flat-equalities",S.includes("have exactA : A=n")&&S.includes("have exactB : B=A"));
 test("width:same-growing-equality",S.includes("have exactC : C+1=B"));
 for(const [d,W,vals]of [["a","A",rawParents[0]],["b","B",rawParents[1]],["c","C",rawParents[2]]]){
  for(let i=0;i<7;i++)test("prefix:"+d+i,S.includes("have "+d+i+" : columnSum "+d+" "+W+" "+i+"="+vals[i]+" :=\n    congrArg (fun w : List Nat => w.getD "+i+" 0) head"+W));
 }
 for(const [row,value]of [["A",1],["B",0],["C",1]]){
  const d=row.toLowerCase();
  test("ordinary:low6"+row,S.includes("have low6"+row+" : carry (columnSum "+d+" "+row+") 6="+value+" := by\n    simp only [DecimalDigits.carry,"+[0,1,2,3,4,5].map(i=>d+i).join(",")+"]"));
 }
 for(const k of ["flat_zero_one_emits_one","flat_one_one_emits_nine","flat_one_zero_emits_ten","flat_zero_one_emits_fourteen","growing_four_limits_next"]){
  test("nat:private-helper:"+k,S.includes("private theorem "+k));
  test("nat:helper-used:"+k,(S.match(new RegExp(k,"g"))||[]).length===2);
 }
 const draft=I.current.natDraft,begin=draft.indexOf("private theorem"),end=draft.indexOf("\nend Direct196Overflow.");
 test("nat:draft-literal",S.includes(draft.slice(begin,end).trim()));
 test("nat:no-scalar-enumeration",!S.includes("Fin 19")&&!S.includes("List.range 19"));
 test("nat:growing-recurrence-retained",S.includes("reverse7C emitted7C emitted8C"));
 test("nat:next-remainder-bound",S.includes("Nat.mod_lt _ (by decide)"));
 test("contradiction:17-versus13",S.includes("(carry (columnSum c C) (C-8)) (columnSum c C 8) 17")&&S.includes("emittedNext : u=(z+x/10)%10+(x+b)%10) : u≤13"));
 test("flat:coordinate7-maps",S.includes("mapA 7 (by omega),one")&&S.includes("mapB 7 (by omega),aSeven"));
 test("flat:coordinate8-maps",S.includes("mapA 8 (by omega),nine")&&S.includes("mapB 8 (by omega),aEight"));
 test("growing:coordinate7-map",S.includes("mapC 7 (by omega),bSeven,low7C"));
 test("growing:coordinate8-map",S.includes("mapC 8 (by omega),bEight,low8C"));
 test("source:no-inherited-mem-cons-risk",!S.includes("List.mem_cons"));
 for(const [m,r]of Object.entries(old.providers))test("literal-qualified:"+m,eq(P.providers[m],r));
 test("literal-lift-row",eq(P.providers[I.parents.lift_row.module],I.parents.lift_row));
 test("literal-first-cap",eq(P.pending_providers[old.targets[0].module],old.targets[0]));
 test("partition:85/1/1",P.provider_count===85&&P.pending_provider_count===1&&P.target_count===1);
 test("partition:83/2",P.original_provider_count===83&&P.accepted_followon_provider_count===2);
 const all={...P.providers,...P.pending_providers,[T.module]:T};
 for(const [m,r]of Object.entries(all))test("graph-imports:"+m,eq(P.graph[m],r.imports));
 test("graph:87/150",P.node_count===87&&P.reachable_node_count===87&&P.project_import_edges===150);
 const order=new Map(P.topological_order.map((m,i)=>[m,i]));
 test("graph:topological",Object.keys(all).every(m=>P.graph[m].every(d=>!all[d]||order.get(d)<order.get(m))));
 test("qualification:source-only",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 test("qualification:zero-computation",["native_actions","provider_replays","object_acquisitions","new_inverse_values","new_pruning_rounds","boundary_evaluations"].every(k=>P[k]===0));
 return {schema:"p196-g47-last-head-author-result-v1",status:failures.length?"FAIL_SOURCE_API_REVIEW":"PASS_SOURCE_API_REVIEW",checks:tests.length,failed:failures.length,failures,details:tests,qualification:I.qualification};
};
