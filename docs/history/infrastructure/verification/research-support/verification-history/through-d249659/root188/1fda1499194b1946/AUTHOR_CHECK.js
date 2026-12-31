return (function(I){
"use strict";
const H=new Function(I.hash_helper.body)();
const checks=[];
function need(name,pass,detail=null){checks.push({name,pass:!!pass,detail});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function samePin(a,b){return !!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob||a.blob)===(b.git_blob||b.blob);}
function identity(name,v){need("identity:"+name,samePin(H.pin(v.body),v.pin));}
for(const k of ["source","full","imported","contracts","plan","argument","parent_plan","historical_execution","historical_plan","historical_checkpoint","initial_partial","original_complete_source","source_correction","preparation_history","hash_helper"])identity(k,I[k]);
for(const [k,v]of Object.entries(I.references))identity("API:"+k,v);
for(const [k,v]of Object.entries(I.f894))identity("F894:"+k,v);
const P=JSON.parse(I.plan.body),O=JSON.parse(I.parent_plan.body),C=JSON.parse(I.contracts.body),S=I.source.body,F=I.full.body,A=I.imported.body;
const module="P196.Direct196Overflow.BFourteenEighteenOneZeroFifthNineExclusion";
const endpoint="Direct196Overflow.BFourteenEighteenOneZeroFifthNineExclusion.actual_fourteen_eighteen_one_zero_fifth_nine_impossible";
const expectedHeader="theorem actual_fourteen_eighteen_one_zero_fifth_nine_impossible\n    (t n k : Nat) (d : Nat → Nat) (room : 6≤n) (kbit : k<2)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 6=[14,18,1,4+9*k,0,9]) : False";
need("one_public_theorem",(S.match(/^theorem /gm)||[]).length===1);
need("six_private_helpers",(S.match(/^private theorem /gm)||[]).length===6);
need("exact_original_public_premises",S.includes(expectedHeader+" := by"));
need("contract_whole_header",C.public.length===1&&C.public[0].header===expectedHeader);
need("source_and_audit_contract_pins",samePin(C.source,I.source.pin)&&samePin(C.full,I.full.pin)&&samePin(C.imported,I.imported.pin));
need("full_exact_type",F.includes("example : ∀ (t n k : Nat) (d : Nat → Nat),\n    6≤n → k<2 → Canonical (orbit 196 t) d n →\n    wordPrefix (columnSum d n) 6=[14,18,1,4+9*k,0,9] → False :="));
need("full_exact_assignment",F.includes("@"+endpoint));
need("full_one_axiom_query",(F.match(/^#print axioms /gm)||[]).length===1&&F.includes("#print axioms "+endpoint));
need("imported_one_axiom_query",(A.match(/^#print axioms /gm)||[]).length===1&&A.includes("#print axioms "+endpoint));
need("no_new_axioms_holes_native_decide",!/\bsorry\b|^axiom\s|native_decide/gm.test(S));
need("explicit_no_autoimplicit",S.includes("set_option autoImplicit false"));
need("no_linter_suppression",!S.includes("linter.unusedVariables false"));
need("five_local_nextWidth_folds",(S.match(/change nextWidth q K=n at next/g)||[]).length===5);
need("explicit_same_q_supplier_goal",S.includes("canE q0 (by change 11≤q 1; omega)"));
need("private_f894_alias_exact",S.includes("let supplier := `P196.Direct196Overflow.BFiveNineTenFifteenFourSixth"));
need("private_ten_alias_exact",S.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
need("private_doublezero_alias_exact",S.includes("let supplier := `P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion"));
for(const a of C.called_apis){
 const r=I.references[a.supplier];
 need("exact_called_header:"+a.supplier+":"+a.name,!!r&&samePin(a.source,r.pin)&&r.body.includes(a.header+" :="));
}
need("all24_called_apis",C.called_apis.length===24);
for(const [k,v] of Object.entries(I.references)){
 const rows=Object.values(P.providers).filter(r=>samePin(r.source,v.pin));
 need("API_provider_identity:"+k,rows.length===1);
}
const imports=[...S.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
need("target_imports_literal",eq(imports,P.targets[0].imports)&&eq(imports,P.graph[module]));
need("127_0_1_128",Object.keys(P.providers).length===127&&Object.keys(P.pending_providers).length===0&&P.targets.length===1&&P.node_count===128);
need("declared_counts",P.accepted_provider_count===127&&P.pending_provider_count===0&&P.target_count===1);
need("all124_whole_rows_literal",Object.keys(O.providers).length===124&&Object.entries(O.providers).every(([m,r])=>eq(r,P.providers[m])));
const rows={...P.providers,[module]:P.targets[0]};
need("all_graph_rows_exact",Object.keys(P.graph).length===128&&Object.entries(rows).every(([m,r])=>eq(r.imports,P.graph[m])));
const project=Object.values(P.graph).flat().filter(m=>m.startsWith("P196."));
const total=Object.values(P.graph).flat().length;
need("197_project_202_declared_5_standard",project.length===197&&total===202&&P.project_import_edges===197&&P.total_declared_import_edges===202&&P.standard_import_edges===5);
need("only_known_standard_roots",Object.values(P.graph).flat().filter(m=>!m.startsWith("P196.")).every(m=>P.standard_roots.includes(m)));
const order=P.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
need("exact_unique_topology",order.length===128&&pos.size===128&&Object.keys(rows).every(m=>pos.has(m)));
need("every_import_earlier",Object.entries(P.graph).every(([m,ds])=>ds.filter(d=>d.startsWith("P196.")).every(d=>pos.has(d)&&pos.get(d)<pos.get(m))));
const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m])if(d.startsWith("P196."))visit(d);}visit(module);
need("minimal_all128_reachable",seen.size===128);
need("target_exact_source_audits",samePin(P.targets[0].source,I.source.pin)&&samePin(P.targets[0].audit,I.full.pin)&&samePin(P.targets[0].imported_audit,I.imported.pin));
need("target_uncompiled_no_object",P.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&P.targets[0].object===null);
const FR=JSON.parse(I.f894.row.body),FA=JSON.parse(I.f894.acceptance.body),FO=JSON.parse(I.f894.outcome.body),FC=JSON.parse(I.f894.completion.body);
need("actual_f894_row_literal",eq(P.providers[FR.module],FR));
need("actual_f894_source_exact",samePin(FR.source,I.references.D790.pin)&&samePin(FA.source,FR.source));
need("actual_f894_four_gates",FO.status==="PASS_LOCAL_ALL_FOUR_GATES"&&FO.stages.length===4&&FO.stages.every(s=>s.status==="PASS"&&s.returncode===0)&&FO.not_run_required_stages.length===0);
need("actual_f894_query_counts",eq(FA.original_query_counts,[0,0,2,2]));
need("actual_f894_object_join",samePin(FA.object,FR.object));
need("actual_f894_nonpromotion",FA.canonical_pool_admission===false&&FR.authority.canonical_pool_admission===false);
need("actual_f894_no_provider_replay",FO.accepted_provider_replays_started===0&&FO.accepted_source_recompilations_started===0);
need("actual_f894_completion",FC.status==="PASS_LOCAL_ALL_FOUR_GATES"&&FC.accepted===true);
const HE=JSON.parse(I.historical_execution.body),HP=JSON.parse(I.historical_plan.body);
need("historical_overall_failure_preserved",HE.status==="FAILED"&&HE.completed===5&&HE.failed===1&&HE.blocked===14);
need("two_historical_additions",I.historical_rows.length===2);
for(const r of I.historical_rows){
 const auth=r.authority,index=Number(auth.json_pointer.split("/").pop()),rec=HE.targets[index];
 need("historical_row_literal:"+r.module,eq(P.providers[r.module],r));
 need("historical_result_whole:"+r.module,eq(auth.original_module_result,rec));
 need("historical_plan_whole:"+r.module,HP.targets.some(t=>eq(t,auth.original_target_plan_record)));
 need("historical_source_and_object:"+r.module,samePin(r.source,rec.source_pin)&&samePin(r.object,rec.object_pin));
 need("historical_three_stages:"+r.module,rec.status==="PASSED"&&rec.stages.length===3&&rec.stages.every(s=>s.status==="passed"&&s.exit_code===0&&s.wall_timeout===false));
 need("historical_same_object:"+r.module,rec.same_object_after_replay_and_audit===true&&rec.accepted_inputs_unchanged===true);
 need("historical_no_fourth_or_promotion:"+r.module,auth.original_stage_count===3&&auth.full_literal_type_audit_claimed===false&&auth.canonical_pool_admission===false);
 need("historical_text_authority_pins:"+r.module,samePin(auth.original_execution,I.historical_execution.pin)&&samePin(auth.original_plan,I.historical_plan.pin)&&samePin(auth.original_checkpoint,I.historical_checkpoint.pin));
}
const fix=JSON.parse(I.source_correction.body),ed=fix.edits[0];
need("one_prospective_goal_fold",fix.edits.length===1&&I.original_complete_source.body.split(ed.before).length===2&&I.source.body.split(ed.after).length===2);
need("whole_source_fold_forward",I.original_complete_source.body.replace(ed.before,ed.after)===S);
need("whole_source_fold_inverse",S.replace(ed.after,ed.before)===I.original_complete_source.body);
need("17_byte_prospective_fold",I.source.pin.bytes-I.original_complete_source.pin.bytes===17);
need("source_no_native_failure_claim",fix.status==="SOURCE_ONLY_PROSPECTIVE_REPAIR_BEFORE_ANY_ENTRY"&&fix.native_actions===0);
const leaf=[];let tested=0;
for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
 tested++;if(a===Math.floor((x+1)/10)&&1===Math.floor((x+b)/10)&&9+10*(a+1)===2*x+1+b)leaf.push({x,a,b});
}
need("new76_assignment_neutral_leaf",tested===76&&eq(leaf,[{x:14,a:1,b:0}]),{tested,solutions:leaf});
need("author_scope_not_peer",I.scope.author_owned===true&&I.scope.independent_peer===false);
need("no_native_provider_object_graph_replay",I.scope.new_native_actions===0&&I.scope.provider_replays===0&&I.scope.object_payload_acquisitions===0&&I.scope.prior_graph_recomputations===0);
return {schema:"p196.b1418109.author-result.v1",status:checks.every(c=>c.pass)?"PASS_AUTHOR_SOURCE_METADATA":"FAIL_AUTHOR_SOURCE_METADATA",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,new_scalar_leaf:{tested,solutions:leaf},source_status:"SOURCE_ONLY_UNCOMPILED",native_actions:0,independent_peer:false};
})(I);
