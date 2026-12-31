function reviewCZero(I) {
const source=(function reviewCZeroSource(I) {
const H=new Function(I.hash_utility.body)(),decl=new Function("return "+I.declaration_utility.body)();
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pid=p=>p.git_blob??p.blob;
function need(id,pass,detail=null){checks.push({id,pass:!!pass,detail:pass?null:detail});}
function exact(id,x){const p=H.pin(x.body);need("identity:"+id,p.bytes===x.pin.bytes&&p.sha256===x.pin.sha256&&p.git_blob===pid(x.pin),{expected:x.pin,actual:p});}
for(const key of ["source","full","imported","saved_cells","hash_utility","declaration_utility"])exact(key,I[key]);
const S=I.source.body,F=I.full.body,A=I.imported.body;
const mod="P196.Direct196Overflow.BFourteenThirteenSixNineZeroExclusion";
const ns="Direct196Overflow.BFourteenThirteenSixNineZeroExclusion";
const name="actual_fourteen_thirteen_six_nine_zero_impossible",end=ns+"."+name;
const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
const expectedHeader="theorem actual_fourteen_thirteen_six_nine_zero_impossible\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 5=[14,13,6,9,0]) : False";
const publicDecl=decl(S,name),header=publicDecl.slice(0,publicDecl.indexOf(" := by"));
need("literal-public-contract",header===expectedHeader);
need("one-public-theorem",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[name]));
need("no-public-definitions",!/^def\s/m.test(S));
need("no-unchecked-proof-command",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S));
need("known-tactics-only",!/\bby_contra\b/.test(S)&&!/\bprefix\b/.test(S));
need("elaboration-options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
need("source-imports",eq(imports(S),["Lean","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","P196.Actual196TwoFourteenPZeroAOneTenNineOneExclusion"]));
need("audit-imports",eq(imports(F),[mod])&&eq(imports(A),[mod]));
need("stage-query-contract",eq([queries(S).length,0,queries(A).length,queries(F).length],[0,0,1,1])&&eq(queries(A),[end])&&eq(queries(F),[end]));
const examples=[...F.matchAll(/^example([\s\S]*?) :=\n  ([^\n]+)/gm)];
need("full-one-example",examples.length===1);
need("literal-full-header",examples[0]?.[1].replace(/\s+/g," ").trim()===expectedHeader.slice(("theorem "+name).length).replace(/\s+/g," ").trim());
need("full-ordered-call",examples[0]?.[2]===end+" t n d room can head");
need("no-public-clock-or-mode-premise",!/(?:100|102|109)\s*≤|\bcarry\b/.test(header));
const byModule=new Map(I.suppliers.map(x=>[x.module,x]));
need("supplier-unique-modules",byModule.size===I.suppliers.length);
for(const x of I.suppliers)exact("supplier:"+x.module,x);
for(const x of I.apis){exact("api:"+x.module+"."+x.name,x);need("whole-defining-api:"+x.name,byModule.has(x.module)&&decl(byModule.get(x.module).body,x.name)===x.body);}
need("complete-used-api-set",I.apis.length===17&&I.suppliers.length===8);
const macros=[
["reuseCZeroParent","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","Direct196Overflow.BFiveNineTenFifteenFourSixth",["ng_step","previous_context"]],
["reuseCZeroTen","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",["growing_emission","ng_cell"]],
["reuseCZeroSixteen","P196.Actual196TwoFourteenPZeroAOneSixteenNine","Actual196TwoFourteenPZeroAOne",["growing_second_below_head_impossible"]]];
for(const [macro,module,namespace,names]of macros){
const start=S.indexOf('macro "'+macro+'["'),stop=S.indexOf("\n\n",start),part=S.slice(start,stop);
need("private-module:"+macro,start>=0&&part.includes("let supplier := "+String.fromCharCode(96)+module)&&part.includes("let space := "+String.fromCharCode(96)+namespace));
need("private-namespace:"+macro,byModule.get(module)?.body.includes("namespace "+namespace));
const uses=[...S.matchAll(new RegExp(macro+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]);
need("private-call-set:"+macro,eq([...new Set(uses)].sort(),[...names].sort()));
for(const n of names)need("private-definition:"+macro+":"+n,/^private theorem /.test(decl(byModule.get(module).body,n)));
}
const expectedSteps=[[0,0,0,14],[1,0,0,13],[2,0,1,6],[0,0,0,16],[2,0,1,3],[3,1,1,10],[0,0,0,8],[1,0,0,4],[2,0,0,11],[3,0,1,14],[0,0,0,4],[1,0,0,2],[2,0,0,5],[3,0,1,17]];
const actualSteps=[...S.matchAll(/reuseCZeroParent\[ng_step\] q n (\d+) (\d+) (\d+) (\d+)/g)].map(x=>x.slice(1).map(Number));
need("all-fourteen-ng-step-arguments",eq(actualSteps,expectedSteps));
for(let i=0;i<actualSteps.length;i++){const [index,lo,hi,v]=actualSteps[i];need("ng-step-guards:"+i,index<=3&&lo<2&&hi<2&&1<=v&&v<=17&&v!==9);}
const first=decl(S,"previous_fourteen_thirteen_six_nine_zero");
need("first-same-actual-map",first.includes("reuseCZeroParent[previous_context] t n d")&&first.includes("have width : K=n")&&first.includes("subst K")&&first.includes("refine ⟨e,canE,?_⟩"));
need("joint-nine-zero-physical-cells",first.includes("reuseCZeroTen[ng_cell] q n 3 1 0 9")&&first.includes("reuseCZeroTen[ng_cell] q n 4 (carry q 4) 0 0")&&first.includes("have q3 : q 3=4")&&first.includes("have q4 : q 4=0"));
const g=decl(S,"previous_seven_six_thirteen_four_zero");
need("accepted-seven-six-actual-mode",g.includes("actual_seven_six_growing_predecessor t n 13 4 d")&&g.includes("⟨e,K,canE,_next,maps,one,width,first,_tail⟩"));
need("growing-source-width",g.includes("(room : 7≤n)")&&g.includes("K+1=n"));
need("growing-typed-source-bounds",[1,2,3].every(i=>g.includes("have bound"+i+" : q "+i+"≤18")));
need("growing-emission-indices",eq([...g.matchAll(/reuseCZeroTen\[growing_emission\] q K (\d+)/g)].map(x=>+x[1]),[1,2,3,4]));
need("growing-reverse-indices",eq([...g.matchAll(/folded_carry_transition q K (\d+)/g)].map(x=>+x[1]),[1,2,3]));
need("growing-low-normalizations",g.includes("rw [out1,q0,low1]")&&g.includes("rw [out2,q1,low2,far2]")&&g.includes("rw [out3,q2,low3]"));
need("growing-fifth-retained",g.includes("0=(q 4+carry q 4)%10+(q 3+carry q (K-4))%10")&&g.includes("have q3 : q 3=10"));
const n16=decl(S,"previous_sixteen_nine_three_ten");
need("neutral-nine-sixteen-retained",n16.includes("reuseCZeroTen[ng_cell] q n 1 0 0 9")&&n16.includes("have q1 : q 1=4")&&n16.includes("have far2 : carry q (n-2)=1"));
for(const [n,v,u,p]of [["previous_eight_four_eleven_fourteen",8,4,"[11,14]"],["previous_four_two_five_seventeen",4,2,"[5,17]"]]){
const b=decl(S,n);
need("accepted-mode-exclusion:"+n,b.includes("short_forward_nongrowing "+v+" ["+u+",")&&b.includes(v+" "+u+" "+p+" s (by decide) (by decide) (by decide) h"));
need("same-ng-width:"+n,b.includes("have width : K=n")&&b.includes("subst K")&&b.includes("refine ⟨e,canE,?_⟩"));
}
need("width-five-reflection",publicDecl.includes("show n-1-0=4")&&publicDecl.includes("q0,q4] at reflected"));
need("width-six-reflection",publicDecl.includes("show n-1-1=4")&&publicDecl.includes("q1,q4] at reflected"));
need("one-width-decrement",publicDecl.includes("have roomK : 6≤K")&&publicDecl.includes("previous_seven_six_thirteen_four_zero (t-1) n e1"));
const expectedClockCalls=[
"previous_fourteen_thirteen_six_nine_zero t n d large can head",
"previous_seven_six_thirteen_four_zero (t-1) n e1 large can1 head1",
"previous_sixteen_nine_three_ten (t-1-1) K e2 roomK can2 head2",
"previous_eight_four_eleven_fourteen (t-1-1-1) K e3 roomK can3 head3",
"previous_four_two_five_seventeen (t-1-1-1-1) K e4 roomK can4 head4",
"actual_two_one_two_eighteen_nongrowing_step (t-1-1-1-1-1) K e5"];
for(let i=0;i<expectedClockCalls.length;i++)need("same-clock-and-witness:"+i,publicDecl.includes(expectedClockCalls[i]));
need("terminal-canonical-witness",publicDecl.includes("⟨e6,J,can6,sameWidth,_next6,_maps6,_zero6,_current6,head6,_relation6⟩")&&publicDecl.includes("(t-1-1-1-1-1-1) J e6 (by omega) can6 head6"));
need("terminal-cap-reuse",publicDecl.includes("exact one_zero_eleven_eight_growing_history_impossible\n    (t-1-1-1-1-1-1) J e6 (by omega)"));
const step=I.apis.find(x=>x.name==="SameNongrowingFourStep").body;
need("terminal-step-conjunct-order",step.includes("Canonical (orbit 196 (t-1)) e K ∧ K = L ∧")&&step.includes("wordPrefix (columnSum d L) 4 = p ∧\n    wordPrefix (columnSum e K) 4 = s ∧\n    NoOverflow p"));
const C=JSON.parse(I.saved_cells.body);
need("saved-diagnostic-source",eq(C.source,I.source.pin)&&C.status==="FINITE_SCALAR_DIAGNOSTICS_NOT_LEAN_VERIFICATION"&&C.provider_replays===0&&C.native_actions===0);
need("saved-one-joint-fixture",C.joint_ng_nine_then_zero.length===1);
const z=C.joint_ng_nine_then_zero[0];
need("saved-ng-fourth-equation",Math.floor((z.q3+1)/10)===z.low4&&Math.floor((z.q3+z.far4)/10)===0&&(z.q3+1)%10+(z.q3+z.far4)%10===9);
need("saved-ng-fifth-equation",Math.floor((z.q4+z.low4)/10)===z.low5&&Math.floor((z.q4+z.far5)/10)===z.far4&&(z.q4+z.low4)%10+(z.q4+z.far5)%10===0);
need("saved-one-growing-fixture",C.same_growing_7_6_13_4_0.length===1);
const a=C.same_growing_7_6_13_4_0[0],q=a.source,f=a.far,l=[0];for(let i=0;i<q.length;i++)l.push(Math.floor((q[i]+l[i])/10));
need("saved-growing-reverse",q.every((v,i)=>f[i]===Math.floor((v+f[i+1])/10)));
need("saved-growing-head",eq([1+q[0]%10,...q.slice(1).map((v,i)=>(v+l[i+1])%10+(q[i]+f[i+1])%10)],[7,6,13,4,0]));
need("saved-growing-first-four",eq(q.slice(0,4),[16,9,3,10]));
need("no-actions",I.native_actions===0&&I.provider_replays===0&&I.object_acquisitions===0&&I.fresh_profile_enumerations===0);
return {schema:"p196-czero-independent-source-api-checks-v1",source:I.source.pin,full:I.full.pin,imported:I.imported.pin,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:"Complete new source/audits, exact defining API bodies, ordered same-witness/clock/carry interfaces and direct validation of two supplied fixtures. No finite-profile enumeration, accepted proof replay, Lean/native action or object acquisition."};
})(I);
const metadata=(function reviewCZeroMetadata(I) {
const H=new Function(I.hash_utility.body)(),checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob});
function need(id,pass,detail=null){checks.push({id,pass:!!pass,detail:pass?null:detail});}
function exact(id,x){need("identity:"+id,eq(H.pin(x.body),pin(x.pin)));}
for(const key of ["plan","authority_report","authority_inputs","authority_actual","authority_checker"])exact(key,I[key]);
const P=JSON.parse(I.plan.body),Q=JSON.parse(I.authority_report.body),A=JSON.parse(I.authority_inputs.body),V=JSON.parse(I.authority_actual.body),B=JSON.parse(A.base_plan.body);
need("selected-authority-input",eq(A.selected_plan,I.plan));
need("author-qualification-bindings",eq(Q.selected_plan,I.plan.pin)&&eq(Q.inputs,I.authority_inputs.pin)&&eq(Q.actual,I.authority_actual.pin)&&eq(Q.checker,I.authority_checker.pin));
need("author-qualification-record",Q.passed===76&&Q.failed===0&&V.passed===76&&V.failed===0&&V.checks.every(x=>x.pass)&&Q.original_pair_joins===1398&&V.original_pair_joins===1398);
need("author-scope-preserved",Q.provider_proof_executions===0&&Q.new_target_native_actions===0&&Q.object_acquisitions===0&&Q.canonical_registry_modified===false);
exact("base-plan",A.base_plan);exact("configuration",A.configuration);exact("accepted-object-index",A.accepted_object_index);
need("base-plan-pin",A.base_plan.pin.git_blob==="a6b07df7514026786b05b09b3ab999bbf8c447d7");
need("counts",Object.keys(B.providers).length===148&&Object.keys(P.providers).length===153&&Object.keys(P.pending_providers).length===0&&P.inherited_provider_count===153&&P.old_provider_count===148&&P.new_historical_provider_count===5&&P.pending_provider_count===0);
for(const [m,r]of Object.entries(B.providers))need("literal-inherited:"+m,eq(P.providers[m],r));
const additions=Object.keys(P.providers).filter(m=>!Object.hasOwn(B.providers,m)).sort();
need("exact-five-additions",eq(additions,A.records.map(x=>x.module).sort()));
const C=JSON.parse(A.configuration.body),X=JSON.parse(A.accepted_object_index.body),allowed=new Set(["propext","Classical.choice","Quot.sound"]);
for(const r of A.records){
for(const k of ["source","report","plan"])exact("original:"+r.module+":"+k,r[k]);
const row=P.providers[r.module],report=JSON.parse(r.report.body),originalPlan=JSON.parse(r.plan.body);
const imports=[...r.source.body.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
need("new-source-and-object:"+r.module,eq(row.source,pin(r.source.pin))&&eq(row.object,pin(report.object))&&eq(pin(report.target.source),row.source)&&eq(pin(originalPlan.source),row.source));
need("new-import-header:"+r.module,eq(imports,row.imports)&&eq(imports,report.target.imports));
need("whole-original-authority:"+r.module,row.authority.kind==="ORIGINAL_HISTORICAL_NATIVE_THREE_GATE"&&eq(row.authority.original_result,report)&&eq(row.authority.result,pin(r.report.pin))&&eq(row.authority.original_plan,pin(r.plan.pin)));
need("original-status:"+r.module,report.status==="PASSED"&&report.same_object_unchanged===true&&report.input_files_unchanged===true&&report.terminal_identity_errors.length===0);
need("original-three-stages:"+r.module,eq(report.stages.map(s=>s.name),["strict-build","official-replay","imported-audit"])&&report.stages.every(s=>s.exit_code===0&&s.status==="passed"&&s.wall_timeout===false));
need("original-axioms:"+r.module,report.target.endpoints.every(n=>[report.build_axioms[n],report.imported_axioms[n]].every(a=>Array.isArray(a)&&a.every(x=>allowed.has(x)))));
need("original-identity-checks:"+r.module,report.provider_compilations===0&&report.provider_replays===0&&report.new_object_encodings===0&&String(originalPlan.runtime.compiler_version).includes("4.19.0"));
for(const stage of report.stages){const log=A.logs[stage.log_pin.blob];need("original-log:"+r.module+":"+stage.name,!!log&&eq(H.pin(log.body),pin(stage.log_pin)));}
if(r.configuration_row){
const old=C.parents.find(x=>x.module===r.module);
need("configuration-row-literal:"+r.module,eq(old,r.configuration_row)&&eq(row.original_configuration_row,old)&&row.original_accepted_objects_index_row===null);
need("configuration-transport:"+r.module,eq(pin(old.native_authority),pin(r.report.pin))&&eq(pin(old.object),row.object)&&eq(row.object_transport,old.locators.object));
}else{
const old=X.find(x=>x.module===r.module);
need("index-row-literal:"+r.module,eq(old,r.index_row)&&eq(row.original_accepted_objects_index_row,old)&&row.original_configuration_row===null);
need("index-transport:"+r.module,old.accepted_native===true&&old.proof_repeated===false&&eq(pin(old.result),pin(r.report.pin))&&eq(pin(old.object),row.object)&&eq(row.object_transport.opaque,old.opaque));
}
need("transport-known-not-acquired:"+r.module,row.object_transport.kind==="existing_gzip_base64_literal_parts"&&row.object_transport.literal_parts.length>0&&row.location_origin.includes("restoration pending"));
}
const target=P.targets[0],mod="P196.Direct196Overflow.BFourteenThirteenSixNineZeroExclusion";
need("one-target",P.targets.length===1&&target.module===mod&&target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
need("source-audit-bindings",eq(target.source,I.source.pin)&&eq(target.audit,I.full.pin)&&eq(target.imported_audit,I.imported.pin));
need("target-full-contract",target.full_theorem_count===1&&target.predicate_bodies===0&&eq(target.theorem_endpoints,["Direct196Overflow.BFourteenThirteenSixNineZeroExclusion.actual_fourteen_thirteen_six_nine_zero_impossible"])&&eq(target.definition_endpoints,[]));
need("new-target-input-literal",eq(A.new_target.source,I.source)&&eq(A.new_target.full,I.full)&&eq(A.new_target.imported,I.imported));
const all={...P.providers,[mod]:target},std=new Set(["Lean","Std"]),G=P.graph,keys=Object.keys(G);
need("graph-node-set",keys.length===154&&P.node_count===154&&eq(Object.keys(all).sort(),keys.toSorted()));
let edgeCount=0;
for(const m of keys){need("graph-header:"+m,eq(G[m],all[m].imports));need("graph-closed:"+m,G[m].every(d=>std.has(d)||Object.hasOwn(all,d)));edgeCount+=G[m].filter(d=>!std.has(d)).length;}
need("graph-edge-count",edgeCount===233&&P.project_import_edges===233);
const order=P.topological_order,pos=new Map(order.map((m,j)=>[m,j]));
need("topological-set",order.length===154&&pos.size===154&&keys.every(m=>pos.has(m)));
need("topological-edges",keys.every(m=>G[m].every(d=>std.has(d)||pos.get(d)<pos.get(m))));
const reached=new Set();function walk(m){if(reached.has(m))return;reached.add(m);for(const d of G[m])if(!std.has(d))walk(d);}walk(mod);
need("minimum-target",reached.size===153&&eq(P.minimal_target_closures[mod],order.filter(m=>reached.has(m))));
for(const s of I.suppliers){need("consulted-source-row:"+s.module,eq(pin(P.providers[s.module].source),s.pin));need("consulted-source-imports:"+s.module,eq([...s.body.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),P.providers[s.module].imports));}
const cap=A.records.find(x=>x.module==="P196.Actual196TwoFourteenPZeroAOneTenNineOneExclusion");
const fetched=I.suppliers.find(x=>x.module===cap.module);
need("terminal-cap-independent-retrieval",fetched.body===cap.source.body&&eq(fetched.pin,cap.source.pin));
need("target-not-native",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
return {schema:"p196-czero-independent-metadata-delta-checks-v1",source:I.source.pin,plan:I.plan.pin,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,counts:{inherited_literal:148,new_original_historical:5,providers:153,pending:0,nodes:154,project_edges:233,minimum:153},reused_original_pair_join_count:1398,scope:"Exact old148-to153 metadata delta and new target graph. Original source/object identities, receipts and existing transports are checked as metadata; no raw object is acquired, no original proof is executed, and the author's1398-pair census is retained without rerun."};
})(I);
return {schema:"p196-czero-independent-whole-source-api-peer-checks-v1",source:I.source.pin,full:I.full.pin,imported:I.imported.pin,plan:I.plan.pin,passed:source.passed+metadata.passed,failed:source.failed+metadata.failed,source_checks:source,metadata_checks:metadata,native_actions:0,provider_replays:0,object_acquisitions:0,fresh_profile_enumerations:0};
}
