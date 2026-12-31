"use strict";
const H=new Function(X.hash_helper.body)(),checks=[];
const ok=(id,v,detail=null)=>checks.push({id,pass:!!v,...(detail===null?{}:{detail})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob??a.logical_git_blob)===(b.git_blob??b.blob??b.logical_git_blob);
const norm=s=>s.replace(/\s+/g,"");
const payload=(scope,path)=>X.payloads.find(x=>x.scope===scope&&x.path===path);
const L=JSON.parse(payload("lower","COMPLETE_INPUTS.json").body),U=JSON.parse(payload("upper","INPUTS.json").body);
const LP=JSON.parse(L.plan.body),UP=JSON.parse(U.plan.body),B=JSON.parse(L.parent_plan.body);
const lowerModule="P196.Direct196Overflow.BFourteenEighteenOneZeroFifthNineExclusion",upperModule="P196.Direct196Overflow.BFourteenEighteenOneThirteenUpperCuts";
const fmodule="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth";
const originalPacketIds=["3085ffba557e467816a5e5d94acb061fb7d1d264","12094d1df92fd47f99d929923429f23116f31894"];
for(let i=0;i<X.packets.length;i++){
 ok("packet.pin."+i,pinEq(H.pin(X.packets[i].body),X.packets[i].pin)&&X.packets[i].pin.git_blob===originalPacketIds[i]);
 const rows=JSON.parse(X.packets[i].body).payloads,scope=i?"upper":"lower";
 for(const r of rows){const body=payload(scope,r.path);ok("whole-payload."+scope+"."+r.path,body&&pinEq(H.pin(body.body),r));}
}
ok("expected29 complete packet payloads",X.payloads.length===29);
function validateBodies(v,path){if(v&&typeof v==="object"){if(typeof v.body==="string"&&v.pin){ok("embedded.pin."+path,pinEq(H.pin(v.body),v.pin));return;}for(const[k,w]of Object.entries(v))validateBodies(w,path+"."+k);}}
validateBodies(L,"lower");validateBodies(U,"upper");
for(const r of X.independently_retrieved_authority)ok("independent-read."+r.pin.git_blob,pinEq(H.pin(r.body),r.pin));
ok("13 independent originals retained",X.independently_retrieved_authority.length===13);
const originals=[L.parent_plan,L.historical_execution,L.historical_plan,L.historical_checkpoint,...Object.values(L.f894),L.references.D790,L.references.ZeroBranch,L.references.DoubleZero];
for(const r of originals){const q=X.independently_retrieved_authority.find(x=>x.pin.git_blob===r.pin.git_blob);ok("embedded-original-equality."+r.pin.git_blob,q&&q.body===r.body);}
ok("lower exact selected source",L.source.pin.git_blob==="ce483bd1f6e6c2b376ee7a368701eb897d92b714");
ok("upper exact selected source",U.source.pin.git_blob==="b22e3c05550e804140d0b0364a254628036e9696");
ok("upper literal parent source",U.parent_source.body===L.source.body);
ok("upper literal parent full",U.parent_full.body===L.full.body);
ok("upper literal parent imported",U.parent_imported.body===L.imported.body);
ok("upper literal parent plan",U.parent_plan.body===L.plan.body);
const decls=s=>[...s.matchAll(/^theorem ([A-Za-z0-9_]+)[\s\S]*?(?=:=)/gm)].map(m=>({name:m[1],header:m[0].trimEnd()}));
const lowerTypes=[["actual_fourteen_eighteen_one_zero_fifth_nine_impossible","(t n k : Nat) (d : Nat → Nat) (room : 6≤n) (kbit : k<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[14,18,1,4+9*k,0,9]) : False"]];
const upperTypes=[["actual_fourteen_eighteen_one_thirteen_fifth_zero","(t n v : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 5=[14,18,1,13,v]) : v=0"],["actual_fourteen_eighteen_one_zero_fifth_sixth_bound","(t n k v : Nat) (d : Nat → Nat) (room : 6≤n) (kbit : k<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[14,18,1,4+9*k,0,v]) : v≤8"]];
for(const[scope,S,types,M]of[["lower",L,lowerTypes,lowerModule],["upper",U,upperTypes,upperModule]]){
 const ds=decls(S.source.body);ok(scope+".public count",ds.length===types.length);
 for(const[name,t]of types)ok(scope+".literal full type."+name,ds.some(d=>d.name===name&&norm(d.header)===norm("theorem "+name+" "+t)));
 const clean=S.source.body.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ok(scope+".no proof holes/custom axioms/native_decide",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(clean));
 ok(scope+".no source query",(S.source.body.match(/^#print /gm)||[]).length===0);
 ok(scope+".no new predicate",!/^(?:def|abbrev|opaque) /m.test(clean));
 const endpoints=types.map(([n])=>M.slice(5)+"."+n),q=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ok(scope+".full query inventory",eq(q(S.full.body),endpoints));
 ok(scope+".imported query inventory",eq(q(S.imported.body),endpoints));
 ok(scope+".full imports exact",eq([...S.full.body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[M]));
 ok(scope+".imported imports exact",eq([...S.imported.body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[M]));
 ok(scope+".full assertions count",(S.full.body.match(/^example\b/gm)||[]).length===types.length);
 for(const[n,t]of types)ok(scope+".full endpoint asserted."+n,S.full.body.includes(M.slice(5)+"."+n));
 const target=(scope==="lower"?LP:UP).targets[0];
 ok(scope+".target identities",target.module===M&&pinEq(target.source,S.source.pin)&&pinEq(target.audit,S.full.pin)&&pinEq(target.imported_audit,S.imported.pin));
 ok(scope+".target source-only/null",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
 ok(scope+".target endpoint inventory",eq(target.theorem_endpoints,endpoints)&&target.predicate_bodies===0&&target.definition_endpoints.length===0);
}
const expectedLowerAudit="example:∀(tnk:Nat)(d:Nat→Nat),6≤n→k<2→Canonical(orbit196t)dn→wordPrefix(columnSumdn)6=[14,18,1,4+9*k,0,9]→False:=";
ok("lower whole quantified audit type",norm(L.full.body).includes(expectedLowerAudit));
const examples=[...U.full.body.matchAll(/^example([\s\S]*?)(?=:=)/gm)].map(m=>norm(m[1]));
for(let i=0;i<upperTypes.length;i++)ok("upper literal audit type."+i,examples[i]===norm(upperTypes[i][1]));
ok("lower old124 provider count",Object.keys(B.providers).length===124);
for(const[m,r]of Object.entries(B.providers)){
 ok("old124 whole row."+m,eq(LP.providers[m],r));
 ok("old124 graph."+m,eq(LP.graph[m],B.graph[m]));
}
ok("exact3 additions",eq(Object.keys(LP.providers).filter(m=>!B.providers[m]).sort(),[fmodule,...L.historical_rows.map(r=>r.module)].sort()));
const FR=JSON.parse(L.f894.row.body),FA=JSON.parse(L.f894.acceptance.body),FO=JSON.parse(L.f894.outcome.body),FC=JSON.parse(L.f894.completion.body),FE=JSON.parse(L.f894.entry.body),FM=JSON.parse(L.f894.object_metadata.body);
ok("F894 entire provider row",eq(FR,LP.providers[fmodule]));
ok("F894 original source-only target literal",eq(FR.original_frozen_record,B.targets[0]));
ok("F894 whole acceptance retained",eq(FR.authority.original_acceptance_record,FA));
ok("F894 local scope",FR.status==="LOCAL_FOUR_GATE_VERIFIED"&&FA.status==="LEAN_VERIFIED_LOCAL_FOUR_GATES"&&FA.canonical_pool_admission===false);
ok("F894 exact selected source",pinEq(FR.source,L.references.D790.pin)&&FE.source===FR.source.git_blob&&FC.source===FE.source);
ok("F894 all4 actual receipt",FO.status==="PASS_LOCAL_ALL_FOUR_GATES"&&FO.stages.length===4&&FO.stages.every(s=>s.status==="PASS"&&s.returncode===0&&s.protected_unchanged));
ok("F894 exact original stage order",eq(FO.stages.map(s=>s.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
ok("F894 complete original completion",FC.accepted===true&&FC.actual_stages===4&&FC.not_run_stages.length===0&&pinEq(FC.result,L.f894.outcome.pin));
ok("F894 object identity original metadata",pinEq(FO.generated_objects_preserved[0],FR.object)&&pinEq(FA.object,FR.object));
ok("F894 no current canonical promotion",FO.canonical_pool_admission===false&&FA.current1073_registry_modified===false);
ok("F894 no provider replay/recompile",FO.accepted_provider_replays_started===0&&FO.accepted_source_recompilations_started===0&&FO.accepted_provider_stage_reruns_started===0);
ok("F894 final integrity",FO.final_input_integrity_errors.length===0&&FO.local_final_integrity_errors.length===0&&FO.runtime_inputs_unchanged);
const HE=JSON.parse(L.historical_execution.body),HP=JSON.parse(L.historical_plan.body),HC=JSON.parse(L.historical_checkpoint.body);
ok("Core27 overall failure preserved",HE.status==="FAILED"&&HE.targets.length===6&&HE.targets.filter(t=>t.status==="PASSED").length===5&&HE.targets.at(-1).status==="FAILED_STRICT");
ok("Core27 no accepted rebuilds",HE.accepted_rebuilds===0);
for(const r of L.historical_rows){
 const original=HE.targets.find(t=>t.module===r.module),pr=HP.targets.find(t=>t.module===r.module);
 ok("historical whole row."+r.module,eq(r,LP.providers[r.module]));
 ok("historical exact original result."+r.module,eq(original,r.authority.original_module_result));
 ok("historical exact original plan."+r.module,eq(pr,r.authority.original_target_plan_record));
 ok("historical source object pins."+r.module,pinEq(original.source_pin,r.source)&&pinEq(original.object_pin,r.object));
 ok("historical original3 gates only."+r.module,original.stages.length===3&&original.stages.every(s=>s.exit_code===0&&s.status==="passed"&&!s.wall_timeout)&&r.authority.original_stage_count===3);
 ok("historical unchanged object/inputs."+r.module,original.same_object_after_replay_and_audit===true&&original.accepted_inputs_unchanged===true);
 ok("historical no fabricated fourth/admission."+r.module,r.authority.full_literal_type_audit_claimed===false&&r.authority.canonical_pool_admission===false&&r.authority.original_execution_overall_status==="FAILED");
 ok("historical no restoration/acquisition."+r.module,r.object_transport.raw_bytes_acquired_in_this_task===false&&r.object_transport.current_object_restoration_claimed===false&&r.object_transport.raw_git_publication_claimed===false);
 ok("historical original checkpoint member retained."+r.module,JSON.stringify(HC).includes(JSON.stringify(r.object_transport.original_checkpoint_row)));
 for(const s of original.stages){
  const log=X.original_historical_logs.find(z=>pinEq(z.pin,s.log_pin));
  ok("historical original log."+s.name,log&&pinEq(H.pin(log.body),s.log_pin));
  if(s.name.startsWith("official-"))ok("historical exact empty replay log."+r.module,log?.body==="");
  else{
   const queries=[...log.body.matchAll(/'([^']+)' depends on axioms: \[([\s\S]*?)\]/g)].map(m=>({name:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
   ok("historical full endpoint log."+s.name,eq(queries.map(x=>x.name),original.endpoints)&&queries.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
  }
 }
}
for(const[m,r]of Object.entries(LP.providers))ok("upper127 whole row."+m,eq(UP.providers[m],r));
ok("upper one exact pending parent",Object.keys(UP.pending_providers).length===1&&eq(UP.pending_providers[lowerModule],LP.targets[0]));
function graphChecks(P,id,counts){
 const nodes=Object.keys(P.graph),rows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(t=>[t.module,t]))};
 const edges=Object.values(P.graph).flat(),project=edges.filter(x=>x.startsWith("P196."));
 ok(id+".graph counts",nodes.length===counts[0]&&project.length===counts[1]&&edges.length===counts[2]);
 ok(id+".all rows",eq(nodes.slice().sort(),Object.keys(rows).sort()));
 ok(id+".topological unique cover",P.topological_order.length===nodes.length&&new Set(P.topological_order).size===nodes.length&&eq(P.topological_order.slice().sort(),nodes.slice().sort()));
 const order=new Map(P.topological_order.map((m,i)=>[m,i]));
 for(const[m,deps]of Object.entries(P.graph)){
  ok(id+".literal imports."+m,eq(deps,rows[m].imports));
  ok(id+".ordered incoming."+m,deps.every(d=>d.startsWith("P196.")?order.has(d)&&order.get(d)<order.get(m):P.standard_roots.includes(d)));
 }
 const seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m]||[])if(d.startsWith("P196."))walk(d);}
 for(const t of P.targets)walk(t.module);
 ok(id+".minimal reachable",seen.size===nodes.length&&nodes.every(n=>seen.has(n)));
}
graphChecks(LP,"lower",[128,197,202]);graphChecks(UP,"upper",[129,198,204]);
const calledL=JSON.parse(L.contracts.body).called_apis,calledU=U.called_headers;
for(const a of calledL){const r=L.references[a.supplier];ok("lower API exact header."+a.supplier+"."+a.name,r&&pinEq(r.pin,a.source)&&r.body.includes(a.header));}
for(const a of calledU){const r=U.used_api_sources[a.key];ok("upper API exact header."+a.key+"."+a.name,r&&pinEq(r.pin,a.source)&&r.body.includes(a.header));}
for(const[k,r]of Object.entries(L.references)){
 const match=Object.entries(LP.providers).filter(([,p])=>pinEq(p.source,r.pin));
 ok("supplier literal qualified source."+k,match.length===1);
 const imports=[...r.body.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ok("supplier literal full imports."+k,match.length===1&&eq(imports,match[0][1].imports));
}
const macroPairs=[
 [L.source.body,"reuse1418109","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","Direct196Overflow.BFiveNineTenFifteenFourSixth",L.references.D790.body],
 [L.source.body,"reuse1418109Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",L.references.Ten.body],
 [L.source.body,"reuse1418109Zero","P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion","Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion",L.references.DoubleZero.body],
 [U.source.body,"reuse1418113Parent",lowerModule,lowerModule.slice(5),L.source.body],
 [U.source.body,"reuse1418113Base","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","Direct196Overflow.BFiveNineTenFifteenFourSixth",L.references.D790.body],
 [U.source.body,"reuse1418113Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",L.references.Ten.body]
];
for(const[s,name,module,ns,body]of macroPairs){
 const start=s.indexOf('macro "'+name+"["),end=s.indexOf("\n\n",start),chunk=s.slice(start,end);
 ok("private macro exact module/namespace."+name,chunk.includes("let supplier := \`"+module)&&chunk.includes("let space := \`"+ns)&&chunk.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 const calls=[...s.matchAll(new RegExp(name+"\\[([A-Za-z0-9_]+)\\]","g"))].map(m=>m[1]);
 for(const n of new Set(calls))ok("private called declaration."+name+"."+n,new RegExp("^private (?:theorem|def) "+n+"\\b","m").test(body));
}
for(const[scope,s,re,count]of[["lower",L.source.body,/reuse1418109\[ng_step\]\s+q n (\d+) (\d+) (\d+) (\d+)/g,10],["upper",U.source.body,/reuse1418113Base\[ng_step\]\s+q n (\d+) (\d+) (\d+) (\d+)/g,7]]){
 const calls=[...s.matchAll(re)].map(m=>m.slice(1).map(Number));ok(scope+".all17 ordinary inverse sites counted",calls.length===count);
 for(const[i,lo,hi,v]of calls)ok(scope+".ordinary inverse valid."+[i,lo,hi,v].join(","),i<6&&lo<2&&hi<2&&v>=1&&v<=17&&v!==9);
}
const correction=JSON.parse(L.source_correction.body),edit=correction.edits[0];
ok("lower exact source-readiness forward",L.original_complete_source.body.replace(edit.before,edit.after)===L.source.body);
ok("lower exact source-readiness inverse",L.source.body.replace(edit.after,edit.before)===L.original_complete_source.body);
ok("lower public type unchanged by readiness edit",eq(decls(L.original_complete_source.body),decls(L.source.body)));
ok("lower17-byte readiness fold",H.pin(L.source.body).bytes-H.pin(L.original_complete_source.body).bytes===17);
ok("upper width6 corner precedes sixth growth",U.source.body.includes("by_cases six : n=6")&&U.source.body.includes("have room7 : 7≤n := by omega")&&U.source.body.indexOf("by_cases six : n=6")<U.source.body.indexOf("q K 5 6 (carry"));
ok("lower width6 reflection before sixth growth",L.source.body.includes("have room7 : 7≤n := by")&&L.source.body.includes("show n-1-0=5 by omega,d0,d5"));
ok("both neutral9 arms retained",L.source.body.includes("rcases choices1 with ⟨q1,low2⟩ | ⟨q1,low2⟩")&&U.source.body.includes("rcases choices with ⟨q1,low2⟩ | ⟨q1,low2⟩"));
ok("own clock at historical314 exclusion",L.source.body.includes("actual_width_five_three (t-1) n e")&&U.source.body.includes("actual_width_five_three (t-1) n e"));
ok("no external action",Object.values(X.scope).every(v=>v===0));
return {schema:"p196.14181-two-source-independent-checks.v1",reviewer:X.reviewer,checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,selected:{lower:L.source.pin,upper:U.source.pin},graph:{lower:{providers:127,pending:0,nodes:128,project_edges:197,all_edges:202},upper:{providers:127,pending:1,nodes:129,project_edges:198,all_edges:204}},scope:X.scope};

