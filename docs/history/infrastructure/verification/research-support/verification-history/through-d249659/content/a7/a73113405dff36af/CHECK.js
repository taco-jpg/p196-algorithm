"use strict";
const H=new Function(I.hash_helper.body)();
const results=[];
function need(name,ok,detail=null){results.push({name,pass:!!ok,detail});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function samePin(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
function val(k){return I.files[k].body;}
function pin(k){return I.files[k].pin;}
for(const [k,v] of Object.entries(I.files))need("whole_identity:"+k,eq(H.pin(v.body),v.pin));
need("hash_helper_identity",eq(H.pin(I.hash_helper.body),I.hash_helper.pin));
const old=val("original_source"),now=val("source"),D=JSON.parse(val("delta"));
need("source_original_pin",eq(D.original_source,pin("original_source")));
need("source_selected_pin",eq(D.selected_source,pin("source")));
need("four_exact_hunks",D.edits.length===4);
need("actual114_bytes_delta",pin("source").bytes-pin("original_source").bytes===114);
let f=old,rev=now;
for(const e of D.edits){need("forward_unique:"+e.id,f.split(e.before).length===2);f=f.replace(e.before,e.after);}
for(const e of [...D.edits].reverse()){need("inverse_unique:"+e.id,rev.split(e.after).length===2);rev=rev.replace(e.after,e.before);}
need("complete_forward",f===now);need("complete_inverse",rev===old);
const firstExpected="      exact actual_one_large_impossible (t-1) K e clock (by omega)\n        canE q0 (by change 11≤q 1; omega)";
const secondExpected="      exact actual_three_large_impossible (t-1) K e (by omega) (by omega)\n        canE q0 (by change 13≤q 1; omega)";
need("first_defeq_goal_only",D.edits[0].after===firstExpected);
need("second_defeq_goal_only",D.edits[1].after===secondExpected);
need("explicit_same_q_bound",D.edits[2].after==="  have bound2 : q 2≤18 := ad.2.2.1 2 (by omega)\n  have thirdEq");
need("pbit_retained",D.edits[3].after==="    (p=0 → j=0 → b≠c → f=1) := by\n  by_cases psmall : p<2\n  case neg => exact False.elim (psmall pbit)\n  have h0");
function headers(s){return [...s.matchAll(/^(?:(?:private|protected) )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)].map(m=>{const end=s.indexOf(":=",m.index);return {name:m[1],header:s.slice(m.index,end).trim()};});}
const oh=headers(old),nh=headers(now);
need("all_declaration_headers_literal",eq(oh,nh),{count:nh.length});
const pub=nh.filter(x=>x.header.startsWith("theorem "));
need("four_public_endpoints",pub.length===4);
need("all_options_literal",eq(old.match(/^set_option .+$/gm),now.match(/^set_option .+$/gm)));
need("all_imports_literal",eq(old.match(/^import .+$/gm),now.match(/^import .+$/gm)));
need("no_new_sorry_or_axiom",!/\bsorry\b|^axiom\s|^opaque\s.*:=|native_decide/gm.test(now));
need("no_new_linter_disable",!now.includes("linter.unusedVariables false"));
need("accepted_one_threshold",val("api_actual_one_large_impossible").includes("(hsecond : 11 ≤ columnSum d L 1) : False"));
need("accepted_three_threshold",val("api_actual_three_large_impossible").includes("(hsecond : 13 ≤ columnSum d L 1) : False"));
need("both_local_q_bindings_present",(now.match(/let q := columnSum e K/g)||[]).length===(old.match(/let q := columnSum e K/g)||[]).length);
for(const n of pub.map(x=>x.name)){
 need("full_audit_endpoint:"+n,val("original_full").includes(n));
 need("imported_endpoint:"+n,val("original_imported").includes(n));
}
need("full_four_queries",(val("original_full").match(/^#print axioms /gm)||[]).length===4);
need("full_four_type_examples",(val("original_full").match(/^example\b/gm)||[]).length===4);
need("imported_four_queries",(val("original_imported").match(/^#print axioms /gm)||[]).length===4);
need("full_audit_literal_pin",eq(D.full_audit,pin("original_full")));
need("imported_literal_pin",eq(D.imported_audit,pin("original_imported")));
const P=JSON.parse(val("plan")),O=JSON.parse(val("original_plan")),R=JSON.parse(JSON.stringify(P));
delete R.source_successor;R.targets[0].source=O.targets[0].source;
need("whole_plan_inverse",eq(R,O));
need("literal124_rows",Object.keys(P.providers).length===124&&eq(P.providers,O.providers));
need("literal_graph_topology",eq(P.graph,O.graph)&&eq(P.topological_order,O.topological_order));
need("graph125_193",P.node_count===125&&P.project_import_edges===193&&P.pending_provider_count===0);
need("target_selected_source",eq(P.targets[0].source,pin("source")));
need("target_source_only_null_object",P.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&P.targets[0].object===null);
need("fresh_source_distinct",pin("source").git_blob!==pin("original_source").git_blob);
need("plan_full_imported_literal",eq(P.targets[0].audit,pin("original_full"))&&eq(P.targets[0].imported_audit,pin("original_imported")));
need("plan_exact_repair_bound",eq(P.source_successor.exact_repair,pin("delta")));
need("original_whole_source_peer_literal",eq(D.original_complete_source_peer,pin("original_peer_map")));
const out=JSON.parse(val("outcome"));
need("original_outcome_identity",samePin(D.original_outcome,pin("outcome")));
need("original_failure_preserved",out.status==="FAILED_OR_INCOMPLETE_PRESERVED"&&out.accepted_modules.length===0);
need("one_actual_failed_compile",out.stages.length===1&&out.stages[0].kind==="compile"&&out.stages[0].status==="FAILED_ACTUAL_STAGE"&&out.stages[0].returncode===1);
need("later_three_not_run",eq(out.not_run_required_stages,["default_replay","imported_axiom_audit","full_literal_audit"]));
need("original_source_consumed",out.source_consumption.path.endsWith("/"+pin("original_source").git_blob+".json"));
need("entry_pin_metadata_join",samePin(out.source_consumption.pin,D.original_source_entry));
need("log_bytes_sha_metadata_join",out.stages[0].log.bytes===D.original_log.bytes&&out.stages[0].log.sha256===D.original_log.sha256);
need("no_old_provider_replay",out.accepted_provider_replays_started===0&&out.accepted_provider_stage_reruns_started===0&&out.accepted_source_recompilations_started===0);
need("original_integrity_preserved",out.runtime_inputs_unchanged===true&&out.stages[0].protected_unchanged===true);
need("actual404_scope_preserved",I.first_read_qualification.records.length===2&&I.first_read_qualification.records.every(x=>x.body_observed===false));
const leaf=[];
for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let x=0;x<=18;x++){
 if(b===Math.floor((x+c)/10)&&17===(x+a)%10+(7+9*a+b)%10)leaf.push({a,b,c,q2:x});
}
need("only_new_bound_leaf",eq(leaf,[{a:0,b:1,c:1,q2:9}]),{evaluated:152,solutions:leaf});
return {schema:"p196.c72.proof-repair.distinct-peer-result.v1",status:results.every(x=>x.pass)?"PASS_NARROW_SOURCE_DELTA":"FAIL_NARROW_SOURCE_DELTA",passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,checks:results,new_scalar_diagnostic:{scope:"only the corrected local-q bound leaf, not accepted-provider replay or complete C72 re-enumeration",evaluated:152,solutions:leaf},native_actions:0,python_actions:0,provider_replays:0};
