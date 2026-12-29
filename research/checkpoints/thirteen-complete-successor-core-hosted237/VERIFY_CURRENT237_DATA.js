
const {fingerprint:pin,canon}=H, checks=[];
const check=(name,condition,detail=null)=>{checks.push({name,pass:!!condition,detail});};
const equal=(a,b)=>canon(a)===canon(b), B=built,F=pendingFiles,M=B.model.manifest,I=B.model.identity,G=B.model.graph,T=B.model.target,X=B.model.inputs,A=B.model.template;
function applyText(raw,groups,reverse=false){
 let s=raw;for(const g of reverse?[...groups].reverse():groups){const edits=g.edits||(g.before!==undefined?[g]:[]);for(const e of reverse?[...edits].reverse():edits){const old=reverse?e.after:e.before,nw=reverse?e.before:e.after;check("unique_span:"+g.label+":"+(reverse?"inverse":"forward"),s.split(old).length-1===e.occurrences);s=s.split(old).join(nw);}}
 return s;
}
check("actual_baseline_runner_forward",applyText(F["baseline/HOSTED_RUNNER.py"],B.fullRunnerGroups)===B.files["HOSTED_RUNNER.py"]);
check("actual_baseline_runner_whole_inverse",applyText(B.files["HOSTED_RUNNER.py"],B.fullRunnerGroups,true)===F["baseline/HOSTED_RUNNER.py"]);
check("actual_baseline_workflow_forward",applyText(F["baseline/HOSTED_WORKFLOW.yml.txt"],B.fullWorkflowGroups)===B.files["HOSTED_WORKFLOW.yml.txt"]);
check("actual_baseline_workflow_whole_inverse",applyText(B.files["HOSTED_WORKFLOW.yml.txt"],B.fullWorkflowGroups,true)===F["baseline/HOSTED_WORKFLOW.yml.txt"]);
check("pending_runner_forward",applyText(F["draft/HOSTED_RUNNER.py.txt"],B.pendingDelta.runner_groups)===B.files["HOSTED_RUNNER.py"]);
check("pending_runner_inverse",applyText(B.files["HOSTED_RUNNER.py"],B.pendingDelta.runner_groups,true)===F["draft/HOSTED_RUNNER.py.txt"]);
check("pending_workflow_forward",applyText(F["draft/HOSTED_WORKFLOW.yml.txt"],B.pendingDelta.workflow_groups)===B.files["HOSTED_WORKFLOW.yml.txt"]);
check("pending_workflow_inverse",applyText(B.files["HOSTED_WORKFLOW.yml.txt"],B.pendingDelta.workflow_groups,true)===F["draft/HOSTED_WORKFLOW.yml.txt"]);
const selected=JSON.parse(B.files["HOSTED_RUNNER.py"].match(/^SELECTED_PROVIDERS = (.+)$/m)[1]),rtarget=JSON.parse(B.files["HOSTED_RUNNER.py"].match(/^TARGETS = (.+)$/m)[1]);
check("target_spec_exact",equal(rtarget,[T]));
check("no_python_JSON_null_true_false_in_TARGETS",!/(?<![A-Za-z0-9_])(?:null|true|false)(?![A-Za-z0-9_])/.test(B.files["HOSTED_RUNNER.py"].match(/^TARGETS = (.+)$/m)[1].replace(/"(?:\\.|[^"\\])*"/g,'""')));
check("selected39_unique",selected.length===39&&new Set(selected).size===39);
check("historical55_unique",I.objects.length===55&&new Set(I.objects.map(r=>r.module)).size===55);
check("carrier39_unique",M.objects.length===39&&new Set(M.objects.map(r=>r.module)).size===39);
check("full_graph39",Object.keys(M.accepted_imports).length===39);
check("all_source_imports_selected",T.source_imports.every(m=>selected.includes(m)));
check("target_not_provider",!selected.includes(T.module));
check("known92_parts",M.objects.reduce((n,r)=>n+r.parts.length,0)===92);
check("known88785968_raw_bytes",M.objects.reduce((n,r)=>n+r.expected_object.bytes,0)===88785968);
check("actual236_eight_original_parts",M.objects.at(-1).parts.length===8);
const oldM=JSON.parse(F["KNOWN_ACCEPTED_PROVIDER_RECORDS.json"]),oldI=JSON.parse(F["KNOWN_HISTORICAL_IDENTITIES_54.json"]);
for(let i=0;i<38;i++)check("prior38_carrier_exact:"+oldM.objects[i].module,equal(M.objects[i],oldM.objects[i]));
for(let i=0;i<54;i++)check("prior54_identity_exact:"+oldI.objects[i].module,equal(I.objects[i],oldI.objects[i]));
const graph=M.accepted_imports,visited=new Set(),active=new Set();let cyclic=false,unknown=false;
function visit(m){if(m==="Std")return;if(active.has(m)){cyclic=true;return;}if(visited.has(m))return;if(!(m in graph)){unknown=true;return;}active.add(m);for(const dep of graph[m])visit(dep);active.delete(m);visited.add(m);}
T.source_imports.forEach(visit);
check("source_exact_minimal_closure39",!cyclic&&!unknown&&visited.size===39&&selected.every(m=>visited.has(m)));
for(const row of M.objects){
 const id=I.objects.find(r=>r.module===row.module);
 check("carrier_identity:"+row.module,!!id&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>id[k]===row.expected_object[k])&&id.binding_match===true&&id.symlink===false);
 check("carrier_original_paths_and_pins:"+row.module,row.parts.every(p=>/^[0-9a-f]{40}$/.test(p.commit)&&/^[0-9a-f]{40}$/.test(p.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(p.sha256)&&p.bytes>0&&!p.path.startsWith("/")&&!p.path.split("/").includes("..")));
}
check("six_live_count_joins",equal(X.count_joins,{historical:55,selected:39,carriers:39,restored:39,finalized:39,authority:39}));
for(const span of [
'len(recorded) == 55 and len({row["module"] for row in recorded}) == 55',
'len(SELECTED_PROVIDERS) == 39 and len(set(SELECTED_PROVIDERS)) == 39',
'len(carriers) == 39 and len({row["module"] for row in carriers}) == 39',
'len(self.provider_paths) == 39',
'len(self.report["restored_accepted_objects"]) == 39',
'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 39'
])check("live_count_span:"+span,B.files["HOSTED_RUNNER.py"].includes(span));
check("complete_manifest_schema",M.schema==="p196-closed-accepted-object-carriers-v1"&&M.complete===true&&M.unresolved.length===0);
check("complete_identity",I.complete===true&&I.unresolved.length===0&&I.current_physical_cache_claim===false);
check("current_source_pin",equal(pin(F["source/OneEightLow111ThirteenCompleteSuccessor.lean.txt"]),{bytes:14965,sha256:"6be91ab24fcae555a5b1413dae18d68c31c208b0b22f599050d1493479802096",git_blob_sha1:"f08349d1197e8144879edb1d56503926bfd41e9e",mode:"100644"}));
check("current_full_audit_pin",equal(pin(F["source/OneEightLow111ThirteenCompleteSuccessorAudit.lean.txt"]),{bytes:27974,sha256:"256d9e7a949dcc2d39ae6bfcbbfbd03f783d7e3544e41bbddca2284363e5de9d",git_blob_sha1:"27388573e77d3b027356844cd71e484deeddb5fd",mode:"100644"}));
check("source_peer_exact108_22",pin(F["source_peer/ROOT_SOURCE_REVIEW.json"]).git_blob_sha1==="97af9a256c66f89d123330518dc96fbb6350f0ec");
const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms)\b/.test(l));
check("source_two_queries_exact",equal(commands(F["source/OneEightLow111ThirteenCompleteSuccessor.lean.txt"]),T.source_commands));
check("audit_two_queries_exact",equal(commands(F["source/OneEightLow111ThirteenCompleteSuccessorAudit.lean.txt"]),T.audit_commands));
check("one_full17_literal_contract",T.public_arity===17&&T.full_literal_arity===17&&T.literal_declarations===1&&T.expanded_definitions===26);
for(const[k,p]of Object.entries(X.pin_paths))check("input_pin:"+k,equal(X.pins[k],pin(B.files[p]??F[p])));
check("physical_binding_manifest",M.physical_custody_sha256===B.pins.identity.sha256);
check("physical_binding_runner",B.files["HOSTED_RUNNER.py"].includes('PHYSICAL_CUSTODY = ('+B.pins.identity.bytes+', "'+B.pins.identity.sha256+'")')&&B.files["HOSTED_RUNNER.py"].includes('PHYSICAL_CUSTODY_GIT = "'+B.pins.identity.git_blob_sha1+'"'));
check("physical_binding_workflow",B.files["HOSTED_WORKFLOW.yml.txt"].includes('assert len(custody)=='+B.pins.identity.bytes+' and hashlib.sha256(custody).hexdigest()=="'+B.pins.identity.sha256+'"'));
check("workflow_both_runner_hashes",B.files["HOSTED_WORKFLOW.yml.txt"].split(B.pins.runner.sha256).length-1===2);
check("template_runner_workflow",A.approved_runner_sha256===B.pins.runner.sha256&&A.approved_workflow_sha256===B.pins.workflow.sha256);
check("template_closure",equal(A.closed_manifest_pin,[B.pins.manifest.bytes,B.pins.manifest.sha256])&&A.physical_custody_sha256===B.pins.identity.sha256);
for(const key of ["activation_id","approved_preparation_commit","approved_task_id","task","current_control_review_pin"])check("fresh_null:"+key,A[key]===null);
check("template_disabled",A.enabled===false&&A.no_actual_activation_created===true);
check("operative_ledger_null",A.prior_accounting.all_column50_known_lower_bound_seconds===null&&A.latest_root_accounting_observation.operative_ledger===null);
check("permanent_unknown_preserved",A.prior_accounting.prior_consumed_seconds===null&&A.prior_accounting.all_column50_seconds===null&&A.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&A.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
check("latest_observation_not_operative","10015.0597478219926"===B.model.accounting.latest_reported_known_lower_bound_seconds&&B.model.accounting.fresh_operative_ledger===null);
check("actual236_whole_charge_once",B.model.accounting.actual_latest_unique_event.actual_whole_wrapper_seconds==="49.736121019"&&B.model.accounting.new_cost_added_by_preparation===false);
check("actual236_original_receipt_opaque",B.files["accepted236/LEAN_VERIFICATION.redacted.json"]===accepted.receipt.text&&pin(accepted.receipt.text).git_blob_sha1==="b959838a169f02d602a3e06e9d202019e32455fc");
check("actual236_original_object",M.objects.at(-1).expected_object.git_blob_sha1==="157f6b02fd83f6065ae2e74126ee8e33c98d998d"&&M.objects.at(-1).expected_object.bytes===2776968);
check("actual236_source_and_audit",pin(B.files["accepted236/source/OneEightLow111ThirteenSevenContraction.lean.txt"]).git_blob_sha1==="36512aebc20b4c86287ad7ba232b4ae487352426"&&pin(F["supplier236/FULL_AUDIT_UNADMITTED.lean.txt"]).git_blob_sha1==="813c6a50a9159fb84e5631ce18433019fdfb3aa6");
check("actual236_allparts_publication",M.objects.at(-1).parts.every(p=>p.commit==="31696232b33f89d04b0da0c52f5bbdf2a7faa687"));
check("direct_supplier_actual_publications",Object.values(T.actual_direct_supplier_publications).length===3&&T.actual_direct_supplier_publications.OneEightLow111ThirteenSevenContraction==="31696232b33f89d04b0da0c52f5bbdf2a7faa687");
check("actual797_guard_retained",B.files["HOSTED_RUNNER.py"].includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
check("actual_task_id_nonempty_guard_retained",B.files["HOSTED_RUNNER.py"].includes('bool(task["taskId"].strip())')&&B.files["HOSTED_RUNNER.py"].includes('bool(activation["approved_task_id"].strip())'));
check("current_peer_alias",A.required_current_control_review.operative_alias===P.root+"/CURRENT_CONTROL_REVIEW.json"&&B.files["HOSTED_WORKFLOW.yml.txt"].includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")'));
check("three_gate_execute_body_exact",B.files["HOSTED_RUNNER.py"].slice(B.files["HOSTED_RUNNER.py"].indexOf("    def execute(self):"),B.files["HOSTED_RUNNER.py"].indexOf("    def finalize(self):"))===F["baseline/HOSTED_RUNNER.py"].slice(F["baseline/HOSTED_RUNNER.py"].indexOf("    def execute(self):"),F["baseline/HOSTED_RUNNER.py"].indexOf("    def finalize(self):")));
check("resource_envelope_unchanged",equal(X.resources,JSON.parse(F["baseline/INPUT_BINDINGS.json"]).resources)&&X.runner_budget_seconds===750&&X.final_reserve_seconds===30&&X.job_minutes===14&&X.step_minutes===13);
check("shared_public_helper_exact",pin(F["PUBLIC_EVIDENCE_EXPORT.py.txt"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df");
check("helper_body_in_current_runner",B.files["HOSTED_RUNNER.py"].includes(F["PUBLIC_EVIDENCE_EXPORT.py.txt"]));
check("helper_and_failhook_placement_exact",B.files["HOSTED_RUNNER.py"].slice(B.files["HOSTED_RUNNER.py"].indexOf("    finally:\n        if run is not None:"))===F["baseline/HOSTED_RUNNER.py"].slice(F["baseline/HOSTED_RUNNER.py"].indexOf("    finally:\n        if run is not None:")));
check("no_actual_activation_body",!Object.keys(B.files).some(p=>/(^|\/)ACTIVATION\.json$/.test(p)));
check("no_new_proof_or_runtime_execution",Object.values(X.execution).every(v=>v===0));
return {schema:"p196-sole237-current-author-data-observations-v1",status:checks.every(c=>c.pass)?"PASS":"FAILED",checks,pass:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),historical_suites_repeated:false,current_native_execution:0,current_provider_execution:0};
