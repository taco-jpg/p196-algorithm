function review238PhaseTwo(x,H){
const rows=[],check=(id,ok,evidence)=>rows.push({id,pass:!!ok,...(evidence===undefined?{}:{evidence})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pp=p=>({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1}),same=(a,b)=>!!a&&!!b&&eq(pp(a),pp(b));
const f=x.files,r=f["HOSTED_RUNNER.py"],w=f["HOSTED_WORKFLOW.yml.txt"],b=x.baseline["HOSTED_RUNNER.py"];
const j=p=>JSON.parse(f[p]),q=j("QUERY_INVENTORY.json"),a=j("ACTIVATION.TEMPLATE.json"),i=j("INPUT_BINDINGS.json"),sa=j("CURRENT_SOURCE_AUTHORITY.json"),scope=j("PREPARATION_SCOPE.json"),g=j("SOURCE_IMPORT_CLOSURE.json"),closed=j("CLOSED_ORIGINAL238_AND_DIAGNOSTIC.json"),account=j("CURRENT_PREPARATION_ACCOUNTING.json");
const targets=JSON.parse(r.match(/^TARGETS = (.+)$/m)[1]),providers=JSON.parse(r.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]),target=targets[0];
check("sole_target_name",targets.length===1&&target.module==="OneEightLow111TwelveMiddleSuccessor");
check("target_JSON_values_valid_Python_literals",!/\b(?:null|true|false)\b/.test(JSON.stringify(targets).replace(/"(?:\\.|[^"\\])*"/g,"")));
check("target_matches_all_input_copy",eq(targets,i.ordered_targets));
const source=f["source/"+target.module+".lean.txt"],audit=f["source/"+target.module+"Audit.lean.txt"],sp=H.fingerprint(source),ap=H.fingerprint(audit);
check("exact_current_source_root_authority",same(sp,sa.source)&&same(sp,x.sourcePeer.source)&&same(sp,x.descriptor.source));
check("exact_full_audit_root_authority",same(ap,sa.full_literal_audit)&&same(ap,x.sourcePeer.full_audit)&&same(ap,x.descriptor.audit));
check("runner_source_and_audit_pins",eq(target.source_pin,[sp.bytes,sp.sha256])&&target.source_git_sha1===sp.git_blob_sha1&&eq(target.audit_pin,[ap.bytes,ap.sha256])&&target.audit_git_sha1===ap.git_blob_sha1);
check("current_source_peer_binding",target.source_review_blob===x.sourcePeerPin.git_blob_sha1&&same(x.sourcePeerPin,sa.current.main)&&same(x.sourcePeerPin,a.required_current_source_review_pin)&&x.sourcePeer.current_checks===120&&x.sourcePeer.manual_assessments===15);
check("source_peer_is_source_only",x.sourcePeer.native_verified===false&&x.sourcePeer.performance_verified===false&&sa.current.source_only===true);
check("whole18_17_contract_metadata",eq(q.public_arities,[18,17])&&eq(q.full_literal_arities,[18,17])&&target.literal_declarations===2&&eq(x.sourcePeer.public_arities,[18,17])&&eq(x.sourcePeer.full_literal_arities,[18,17]));
for(const [kind,t] of [["source",source],["audit",audit]]){
const commands=t.split(/\r?\n/).filter(l=>l.trimStart().startsWith("#")),imports=[...t.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),ns=t.match(/^namespace ([A-Za-z0-9_.]+)$/m)[1];
const queries=commands.map(s=>s.startsWith("#check ")?["check",ns+"."+s.slice(7)]:["axioms",ns+"."+s.slice(14)]);
check("complete_ordered_commands:"+kind,commands.length===4&&eq(commands,target[kind+"_commands"])&&eq(commands,q[kind+"_commands"]));
check("complete_ordered_query_names:"+kind,eq(queries,target[kind+"_queries"])&&eq(queries,q[kind+"_queries"]));
check("exact_imports:"+kind,eq(imports,target[kind+"_imports"])&&eq(imports,q[kind+"_imports"]));
}
check("two_complete_literal_declarations",[...audit.matchAll(/^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?/gm)].length===2);
const m=x.manifest,id=x.identities;
check("fixed_identity52_and_no_unresolved",id.objects.length===52&&new Set(id.objects.map(z=>z.module)).size===52&&id.unresolved.length===0);
check("fixed_manifest36_and_no_unresolved",m.objects.length===36&&new Set(m.objects.map(z=>z.module)).size===36&&m.complete===true&&m.unresolved.length===0);
check("exact_selected36",providers.length===36&&new Set(providers).size===36&&eq(providers,g.topological_order)&&eq([...providers].sort(),m.objects.map(z=>z.module).sort()));
check("no_current_target_or_diagnostic_provider",!providers.includes(target.module)&&providers.every(z=>!z.includes("Diagnostic")));
check("manifest_target_custody_and_pin",eq(m.target_order,[target.module])&&m.physical_custody_sha256===H.fingerprint(x.identityText).sha256&&eq(a.closed_manifest_pin,[H.fingerprint(x.manifestText).bytes,H.fingerprint(x.manifestText).sha256]));
check("manifest_and_graph_edges_exact",eq(m.accepted_imports,g.accepted_imports));
const visited=new Set(),active=new Set();let acyclic=true;
function visit(n){if(n==="Std")return;if(active.has(n)){acyclic=false;return;}if(visited.has(n))return;active.add(n);for(const p of m.accepted_imports[n]||[])visit(p);active.delete(n);visited.add(n);}
for(const p of target.source_imports)visit(p);
check("exact_minimal36_reachable",acyclic&&eq([...visited].sort(),[...providers].sort()));
let bytes=0,parts=0;const originals=new Map(id.objects.map(z=>[z.module,z]));
for(const obj of m.objects){const old=originals.get(obj.module);bytes+=old.bytes;parts+=obj.parts.length;
check("selected_original_identity:"+obj.module,old.binding_match===true&&old.symlink===false&&(!obj.expected_object||same(obj.expected_object,old))&&obj.admission&&obj.parts.length>0);
}
check("exact72_parts_81937768_bytes",parts===72&&bytes===81937768&&g.encoded_parts===72&&g.total_object_bytes===81937768,{parts,bytes});
check("six_current_count_joins",eq(i.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
for(const [name,needle] of [["historical","len(recorded) == 52"],["selected","len(SELECTED_PROVIDERS) == 36"],["carrier","len(carriers) == 36"],["restored",'len(self.provider_paths) == 36'],["finalized",'len(self.report["restored_accepted_objects"]) == 36'],["authority",'"accepted_modules": 36']])check("executable_count_gate:"+name,r.includes(needle));
check("same36_provider_restoration_authority",eq(a.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:36,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
check("resource_limits_unchanged",eq(a.limits,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&eq(a.limits,i.resources)&&eq(a.limits,scope.resources));
check("wrapper_and_outer_limits",a.runner_budget_seconds===750&&scope.final_reserve_seconds===30&&scope.job_minutes===14&&scope.step_minutes===13&&w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13"));
function seg(t,start,end){const a=t.indexOf(start);if(a<0)throw Error("missing "+start);const z=end?t.indexOf(end,a+start.length):t.length;if(z<0)throw Error("missing end "+end);return t.slice(a,z);}
for(const [name,start,end] of [
["runtime_resources","LEAN_SHA = ","class VerificationError"],
["manifest_decoder","def validate_closed_manifest(","def parse_queries("],
["query_parser","def parse_queries(","class Run:"],
["download_and_stage","    def download(","    def fetch_source("],
["provider_restore","    def restore_providers(","    def execute("],
["three_gate_execution","    def execute(","    def finalize("],
["failure_excerpt","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],
["public_evidence_helper","def emit_public_admitted_evidence(","def main():"],
["finalization_call_and_cleanup","def main():",null]
])check("protected_exact_body:"+name,seg(r,start,end)===seg(b,start,end));
check("finalize_only_result_label_change",seg(r,"    def finalize(","def validate_activation(").replace("PASS_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE","PASS_TWELVE_MIDDLE_SUCCESSOR_CORE")===seg(b,"    def finalize(","def validate_activation("));
check("activation_only_scope_status_change",seg(r,"def validate_activation(","def emit_leaf_failure_excerpt(").replace("ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY","ROOT_APPROVED_TWELVE_MIDDLE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY")===seg(b,"def validate_activation(","def emit_leaf_failure_excerpt("));
check("one_admitted_target_finalizer",r.includes('return len(admitted) == 1')&&r.includes('"maximum_new_targets"] == 1'));
check("strict_flags_and_default_replay_preserved",r.includes('"-DwarningAsError=true", "-DautoImplicit=false"')&&r.includes('[str(checker), module], source_root, env')&&r.includes('fingerprint(target) == pin'));
check("root797_ownership_guard",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&r.includes('task["taskId"] == activation["approved_task_id"]')&&r.includes('task["fence"] >= 1')&&r.includes('int(time.time() * 1000) < task["expiresAt"]'));
check("template_disabled_fresh_authority",a.enabled===false&&a.activation_id===null&&a.approved_preparation_commit===null&&a.approved_task_id===null&&a.task===null&&a.current_control_review_pin===null&&i.authority.current_control_review===null&&i.authority.operative_ledger===null);
check("fresh_dedup_not_claimed",a.deduplication.selected_target_scope_checked===false&&a.deduplication.no_other_selected_target_launch_active===false&&a.deduplication.no_observed_selected_target_acceptance===false);
check("current_runner_workflow_hash_joins",a.approved_runner_sha256===H.fingerprint(r).sha256&&a.approved_workflow_sha256===H.fingerprint(w).sha256&&w.split(H.fingerprint(r).sha256).length-1===2);
check("root_current_peer_alias",w.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&r.includes('evidence / "control/CURRENT_CONTROL_REVIEW.json"')&&j("CURRENT_CONTROL_REVIEW.REQUIRED.json").required_workflow_review_path==="CURRENT_CONTROL_REVIEW.json");
check("fresh_scope_and_artifact",w.includes(x.descriptor.root+"/ACTIVATION.json")&&w.includes('cancel-in-progress: false')&&w.includes('if: always()')&&w.includes("p196-twelve-middle-successor-repair01-core-native-"));
check("no_operative_ACTIVATION_body",!x.index.members.some(z=>z.path==="ACTIVATION.json"));
check("actual_baseline_consumed_peer",eq(x.actualActivation.current_control_review_pin,[x.baselinePeerPin.bytes,x.baselinePeerPin.sha256])&&x.actualActivation.approved_runner_sha256===H.fingerprint(b).sha256&&x.actualActivation.approved_workflow_sha256===H.fingerprint(x.baseline["HOSTED_WORKFLOW.yml.txt"]).sha256);
check("actual_baseline_head_joins",x.originalIntake.original_head===JSON.parse(f["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]).head&&x.originalIntake.original_run===52574378738);
for(const [key,event,observed] of [["original238",x.originalCost,"625.091372214"],["diagnostic238",x.diagnosticCost,"150.655858570"]]){
check("closed_cost_exact:"+key,event.whole_original_charge_seconds===observed&&closed[key].whole_seconds===observed&&account[key].whole_seconds===observed&&event.counted_once===true&&closed[key].added_again===false&&account[key].added_again===false);
check("opaque_receipt_exact:"+key,same(x.receiptPins[key],closed[key].public_receipt)&&event.public_receipt_git===x.receiptPins[key].git_blob_sha1);
}
check("original_empty_log_actual",same(x.emptyLogPin,closed.original238.raw_log)&&same(x.emptyLogPin,x.originalIntake.raw_original_log)&&x.emptyLogPin.bytes===0);
check("both_history_no_admission",closed.original238.admission===false&&closed.diagnostic238.admission===false&&closed.diagnostic238.marked_object_reuse===false);
check("known_observation_and_unknown_retained",account.known_lower_bound_seconds==="8998.3083945649926"&&account.exact_total_seconds===null&&account.unknown_remainder==="UNQUANTIFIED"&&account.old70705==="INTERRUPTED_UNKNOWN"&&account.current_operative_ledger===null);
check("activation_operative_ledger_unset",a.prior_accounting.all_column50_known_lower_bound_seconds===null&&a.prior_accounting.all_column50_seconds===null&&a.prior_accounting.prior_consumed_seconds===null&&a.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN");
return {schema:"p196-audit-independent238r1-phase-two-v1",checks:rows,passed:rows.filter(z=>z.pass).length,failed:rows.filter(z=>!z.pass)};
}