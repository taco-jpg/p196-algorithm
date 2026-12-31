
const checks=[];
const need=(id,pass,details)=>checks.push({id,pass:!!pass,...(details===undefined?{}:{details})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const Q=JSON.parse(I.selected.request),P=JSON.parse(I.selected.plan),R=JSON.parse(I.selected.provider_row),J=JSON.parse(I.selected.authority_join),F=JSON.parse(I.historical_pending_plan),A=JSON.parse(I.original_late333_files["acceptance.json"]),E=JSON.parse(I.original_late333_files["export.json"]),O=JSON.parse(I.original_late333_files["LEAN_VERIFICATION.json"]),C=JSON.parse(I.original_late333_files["COMPLETION.json"]),old=F.pending_providers[0],T=P.targets[0];
const sourcePath=R.observed_original_source_path,objectPath=R.object_transport.observed_original_path;
for(const[n,s,p]of [["historical_plan",I.historical_pending_plan,I.pins.historical_plan],["selected_plan",I.selected.plan,I.pins.selected_plan],["provider_row",I.selected.provider_row,I.pins.incoming_provider],["authority_join",I.selected.authority_join,I.pins.authority_join],["acceptance",I.original_late333_files["acceptance.json"],I.pins.acceptance],["export",I.original_late333_files["export.json"],I.pins.export],["outcome",I.original_late333_files["LEAN_VERIFICATION.json"],I.pins.outcome],["completion",I.original_late333_files["COMPLETION.json"],I.pins.completion],["request",I.selected.request,I.pins.request]])need(n+"_identity",pinEq(H.pin(s),p));
need("disabled_request",Q.enabled===false&&Q.status==="UNACTIVATED_LOCAL_CONTINUATION_INPUTS");
need("disabled_bindings",Q.activation.source_reservation===null&&Q.activation.source_entry===null&&Q.activation.ready_receipt===null&&Q.activation.controller_peer===null&&Q.activation.invocation===null);
need("no_new_native",Q.native_actions===0&&Q.provider_replays===0&&Q.raw_object_reads===0&&P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
need("original_count26",Object.keys(F.providers).length===26&&F.pending_providers.length===1);
need("selected_count27",Object.keys(P.providers).length===27&&P.provider_count===27&&P.inherited_provider_count===26&&P.local_four_gate_provider_count===1);
need("selected_no_pending",Array.isArray(P.pending_providers)&&P.pending_providers.length===0&&P.pending_provider_count===0);
need("selected_targets_literal",eq(P.targets,F.targets)&&P.targets.length===1&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
need("historical_status_literal",old.status==="SOURCE_ONLY_UNCOMPILED"&&old.object===null&&eq(R.original_frozen_record,old)&&eq(J.original_row,old));
need("authority_join_selected",eq(J.selected_row,R)&&eq(P.providers[R.module],R)&&pinEq(J.original_plan,I.pins.historical_plan)&&pinEq(J.selected_plan,I.pins.selected_plan));
for(const[k,v]of Object.entries(old))if(!["status","object"].includes(k))need("parent_field_literal_"+k,eq(R[k],v));
need("new_authority_status",R.status==="LOCAL_FOUR_GATE_VERIFIED"&&R.authority.kind==="LOCAL_FOUR_GATE_VERIFIED"&&A.status==="LEAN_VERIFIED_LOCAL_FOUR_GATES");
need("original_acceptance_whole",eq(R.authority.original_acceptance_record,A)&&pinEq(R.authority.component_acceptance,I.pins.acceptance));
need("source_identity_matches_acceptance",pinEq(R.source,A.source)&&A.source.git_blob===E.source);
need("object_identity_matches_acceptance",pinEq(R.object,A.object)&&pinEq(R.object,E.raw_object)&&pinEq(R.object,E.raw_git_entry.pin));
need("audit_pins_match_acceptance",R.audit.git_blob===A.full_audit&&R.imported_audit.git_blob===A.imported_audit);
need("imports_match_acceptance",eq(R.imports,A.imports)&&eq(R.imports,["Lean","P196.Direct196Overflow.ForwardPrefix"]));
need("no_registry_promotion",A.canonical_pool_admission===false&&A.current1053_registry_modified===false&&O.canonical_pool_admission===false&&R.authority.canonical_pool_admission===false&&R.authority.current1053_registry_modified===false&&J.registry_promotion===false);
need("acceptance_original_links",pinEq(A.original_export,I.pins.export)&&pinEq(A.outcome,I.pins.outcome)&&pinEq(A.completion,I.pins.completion));
need("selected_original_links",pinEq(R.authority.original_export,I.pins.export)&&pinEq(R.authority.outcome,I.pins.outcome)&&pinEq(R.authority.completion,I.pins.completion));
need("no_carrier_acquisition",R.object_transport.carrier_acquired_during_this_intake===false&&R.object_transport.raw_object_read_during_this_intake===false);
need("carrier_exact_original",pinEq(R.object_transport.lossless_carrier,A.object_readback_carrier)&&pinEq(A.object_readback_carrier,E.raw_object.whole_original_bytes_readback_carrier));
const custody=JSON.parse(I.original_late333_files["RAW_OBJECT_CUSTODY.json"]);
need("original_custody_qualified",pinEq(custody.pin,R.object)&&pinEq(custody.carrier,A.object_readback_carrier)&&custody.raw_git_blob_created===true&&custody.raw_git_direct_readback===false);
need("parent_outcome_pass",O.status==="PASS_LOCAL_ALL_FOUR_GATES"&&eq(O.accepted_modules,[R.module])&&eq(O.target_order,[R.module])&&O.modules.length===1&&O.modules[0].accepted===true);
need("parent_completion_pass",C.status==="PASS_LOCAL_ALL_FOUR_GATES"&&C.accepted===true&&C.actual_stages===4&&C.started_stages===4&&C.not_run_stages.length===0&&C.provider_executions===0);
need("completion_original_binding",pinEq(C.result,I.pins.outcome)&&C.source===R.source.git_blob&&pinEq(C.source_consumption,A.source_entry));
need("original_source_entry_preserved",JSON.parse(I.original_late333_files["SOURCE_CONSUMED.json"]).status==="ENTERED_RESULT_NOT_YET_KNOWN");
need("actual_source_consumption_join",pinEq(H.pin(I.original_late333_files["SOURCE_CONSUMED.json"]),A.source_entry)&&pinEq(O.source_consumption.pin,A.source_entry));
need("no_parent_provider_reentry",O.accepted_provider_replays_started===0&&O.accepted_provider_stage_reruns_started===0&&O.accepted_source_recompilations_started===0&&O.provider_reconstruction_attempts===0);
need("parent_final_integrity",O.runtime_inputs_unchanged===true&&O.final_input_integrity_errors.length===0&&O.local_final_integrity_errors.length===0);
need("parent_four_stages",O.stages.length===4&&O.controlled_subprocesses_started===4&&O.p196_verification_subprocesses_started===4&&O.not_run_required_stages.length===0);
const kinds=["compile","default_replay","imported_axiom_audit","full_literal_audit"];
need("stage_order",eq(O.stages.map(s=>s.kind),kinds)&&eq(R.authority.ordered_original_stages.map(s=>s.kind),kinds)&&eq(Q.ordered_stages,kinds));
for(const [i,s]of O.stages.entries()){
 const r=R.authority.ordered_original_stages[i],stem="01_"+R.module+"_"+(s.kind==="default_replay"?"default_same_object_replay":s.kind),resource="resources/"+stem+".json",log="logs/"+stem+".log",raw=JSON.parse(I.original_late333_files[resource]);
 need("stage_"+i+"_original_resource",eq(raw,s)&&pinEq(H.pin(I.original_late333_files[resource]),r.original_resource));
 need("stage_"+i+"_pass",s.status==="PASS"&&s.returncode===0&&s.started===true&&s.timed_out===false);
 need("stage_"+i+"_limits",s.effective_limits.cpu_count===1&&s.effective_limits.cpu_seconds===600&&Number(s.effective_limits.wall_seconds)===600&&s.effective_limits.memory_bytes===8589934592);
 need("stage_"+i+"_no_overrun",s.measured_cpu_overrun===false&&s.measured_wall_overrun===false&&s.output_limit_exceeded===false);
 need("stage_"+i+"_protected",s.protected_unchanged===true);
 need("stage_"+i+"_source_byte_pin",s.protected_before[sourcePath].bytes===R.source.bytes&&s.protected_before[sourcePath].sha256===R.source.sha256&&eq(s.protected_before[sourcePath],s.protected_after[sourcePath]));
 need("stage_"+i+"_log_pin",pinEq(H.pin(I.original_late333_files[log]),r.original_log)&&s.log.sha256===r.original_log.sha256&&s.log.bytes===r.original_log.bytes);
 need("stage_"+i+"_recorded_elapsed",r.stage_elapsed_seconds===s.stage_elapsed_seconds&&r.wait_elapsed_seconds===s.wait_elapsed_seconds);
 if(i>0){const a=s.protected_before[objectPath],b=s.protected_after[objectPath];need("stage_"+i+"_same_object",a.bytes===R.object.bytes&&a.sha256===R.object.sha256&&eq(a,b));}
 if(i===1){need("official_default_same_object_replay",s.command.length===2&&s.command[1]===R.module&&s.command[0].endsWith("/lean4checker")&&s.query_status==="NOT_EVALUATED"&&r.original_query===null&&I.original_late333_files[log]==="");}
 else{const qPath="queries/"+stem+".json",q=JSON.parse(I.original_late333_files[qPath]);need("stage_"+i+"_query_identity",pinEq(H.pin(I.original_late333_files[qPath]),r.original_query));need("stage_"+i+"_query_pass",s.query_outputs===1&&s.query_status==="PASS_ALL_ORDERED_QUERIES"&&q.status==="PASS_ALL_ORDERED_QUERIES"&&q.expected_output_count===1&&q.events.length===1);need("stage_"+i+"_exact_axioms",q.events[0].name===A.endpoint&&eq(q.events[0].axioms,["propext","Classical.choice","Quot.sound"]));need("stage_"+i+"_query_log",q.raw_log_bytes===s.log.bytes&&q.raw_log_sha256===s.log.sha256);}
}

const sourceText=I.original_late333_files["source/P196/Direct196Overflow/BThreeThreeThreeLateExclusion.lean.txt"];
const fullText=I.original_late333_files["source/audits/BThreeThreeThreeLateExclusionFullAudit.lean.txt"];
const impText=I.original_late333_files["source/audits/BThreeThreeThreeLateExclusionImportedAxioms.lean.txt"];
need("parent_source_literal",pinEq(H.pin(sourceText),R.source));
need("parent_full_literal",pinEq(H.pin(fullText),R.audit));
need("parent_imported_literal",pinEq(H.pin(impText),R.imported_audit));
need("parent_type_scope100_retained",sourceText.includes("(late : 100≤t)")&&fullText.includes("(late : 100≤t)")&&A.formal_statement.includes("(late : 100≤t)"));
for(const r of I.evidence_rows)need("original_owned_file_"+r.path,pinEq(H.pin(I.original_late333_files[r.path]),r.pin));
const restored=new Map(O.restored_accepted_objects.map(r=>[r.module,r]));
need("original_restored26",restored.size===26);
for(const[m,r]of Object.entries(F.providers)){
 need("provider_whole_literal_"+m,eq(P.providers[m],r));
 const a=restored.get(m);
 need("provider_actual_source_"+m,!!a&&a.source_git_blob===r.source.git_blob&&a.source_identity.bytes===r.source.bytes&&a.source_identity.sha256===r.source.sha256);
 need("provider_actual_object_"+m,!!a&&a.object_git_blob===r.object.git_blob&&a.bytes===r.object.bytes&&a.sha256===r.object.sha256&&a.provider_compilation_or_replay===false);
}
need("compile_source_target",O.stages[0].command.at(-1)===R.module.replaceAll(".","/")+".lean"&&O.stages[0].command.includes(objectPath));
const generated=O.generated_objects_preserved[0],moduleResult=O.modules[0];
need("generated_object_binding",O.generated_objects_preserved.length===1&&generated.component_accepted===true&&generated.module===R.module&&generated.logical_git_blob===R.object.git_blob&&generated.bytes===R.object.bytes&&generated.sha256===R.object.sha256&&moduleResult.compiled_object.bytes===R.object.bytes&&moduleResult.compiled_object.sha256===R.object.sha256);
need("future_resource_envelope",Q.limits.cpu_count===1&&Q.limits.cpu_seconds===600&&Q.limits.wall_seconds===600&&Q.limits.memory_bytes===8589934592);
const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),prints=s=>[...s.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
for(const[n,b,p]of [["source",I.selected.source,T.source],["full",I.selected.full_audit,T.audit],["imported",I.selected.imported_audit,T.imported_audit]])need("target_"+n+"_same_pin",pinEq(H.pin(b),p));
need("target_imports_unchanged",eq(imports(I.selected.source),T.imports)&&eq(T.imports,["Lean",R.module]));
need("target_full2_pred0",T.full_theorems===2&&T.predicate_bodies===0&&T.definition_endpoints.length===0);
for(const[n,b]of [["source",I.selected.source],["full",I.selected.full_audit],["imported",I.selected.imported_audit]])need("target_"+n+"_queries",eq(prints(b),T.theorem_endpoints)&&prints(b).length===2);
need("target_query_contract",eq(Q.expected_query_counts,[2,0,2,2]));
need("unchanged_graph_whole",eq(P.graph,F.graph)&&eq(P.topological_order,F.topological_order)&&eq(P.minimal_target_closures,F.minimal_target_closures));
const std=new Set(P.standard_roots),seen=new Set(),active=new Set(),order=[];let error=null;
function visit(n){if(std.has(n)||seen.has(n))return;if(active.has(n)||!P.graph[n])throw Error(n);active.add(n);for(const q of P.graph[n])visit(q);active.delete(n);seen.add(n);order.push(n);}try{visit(T.module);}catch(e){error=String(e);}
need("graph_complete_acyclic",error===null,error);
need("graph28_all_reachable",seen.size===28&&seen.size===Object.keys(P.graph).length&&P.node_count===28&&P.reachable_node_count===28);
const edges=Object.values(P.graph).reduce((n,a)=>n+a.filter(q=>!std.has(q)).length,0);
need("graph43_edges",edges===43&&P.project_import_edges===43);
need("topological_exact",eq(order,P.topological_order));
need("provider_target_partition",Object.keys(P.graph).every(m=>!!P.providers[m]||m===T.module));
const peer=JSON.parse(I.early_source_peer.report);
need("early_peer_source_literal",pinEq(peer.selected.source,T.source)&&pinEq(peer.selected.full_audit,T.audit)&&pinEq(peer.selected.imported_audit,T.imported_audit)&&pinEq(peer.selected.plan,I.pins.historical_plan));
need("early_peer_no_finding",peer.status==="PASS_SOURCE_API_PEER_NO_FINDING_SOURCE_ONLY_UNCOMPILED"&&peer.findings.length===0);
need("intake_links",pinEq(Q.selected_plan,I.pins.selected_plan)&&pinEq(Q.historical_pending_plan,I.pins.historical_plan)&&pinEq(Q.incoming_provider,I.pins.incoming_provider)&&pinEq(Q.authority_join,I.pins.authority_join));
return{schema:"p196-early333-local-continuation-intake-check-result.v1",status:checks.some(c=>!c.pass)?"FAIL_INTAKE_METADATA":"PASS_UNACTIVATED_INTAKE_METADATA",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,selected:I.pins,target:{module:T.module,source:T.source,full:T.audit,imported:T.imported_audit},counts:{original_providers:26,local_four_gate_providers:1,total_providers:27,nodes:28,project_edges:43,target_theorems:2,target_predicates:0},parent_original_stages_verified_from_receipts:4,new_native_actions:0,new_provider_replays:0,raw_object_reads:0,qualification:"Executed original-text receipt/identity/graph/query joins only. No Lean action, provider replay, raw-object acquisition, registry promotion or fresh runtime readiness is claimed."};
