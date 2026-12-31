
const results=[];
function check(name,value,detail=null){results.push({name,passed:!!value,...(detail===null?{}:{detail})});}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
function eq(a,b){return same(canonical(a),canonical(b));}
function obj(name){return JSON.parse(I.files[name].body);}
function blocks(s){const found=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)],out={};for(let i=0;i<found.length;i++){let end=i+1<found.length?found[i+1].index:s.lastIndexOf('if __name__');if(end<found[i].index)end=s.length;out[found[i][1]]=s.slice(found[i].index,end).trimEnd()+"\n";}return out;}
const F=I.files,C=F.controller.body,W=F.workflow.body,P=obj("plan"),A=obj("activation"),D=obj("delta");
const B=blocks(C),O=blocks(F.donor_controller.body),S=obj("native_selection"),G=obj("native_guard"),N=obj("native_config"),PP=obj("native_provider_plan"),HP=obj("native_hosted_plan"),NA=obj("native_activation"),NR=obj("native_final_review"),AR=obj("native_adapter_review");
for(const [name,row]of Object.entries(F))check("whole_input_pin:"+name,eq(H.pin(row.body),row.pin));
check("disabled_status",P.status==="DISABLED_ROOT_REVIEW_REQUIRED_ACTUAL_PARTIAL_EVIDENCE_BOUND"&&!P.execution_authorized);
const actual=obj("actual_outcome"),actualDone=obj("actual_queue_completion");
check("actual_original_ids",P.original_artifact.run===actual.run_id&&P.original_artifact.job===actual.job_id&&P.original_artifact.head===actual.head&&P.original_artifact.artifact===actual.archive.id&&P.original_artifact.archive_bytes===actual.archive.bytes&&P.original_artifact.archive_sha256===actual.archive.sha256&&P.original_artifact.expected_file_count===601&&P.original_artifact.run_attempt===1);
check("actual_partial_original_status",P.original_outcome_status===actual.status&&P.expected_aggregate_status===actualDone.status&&P.expected_aggregate_status==="PARTIAL_OR_FAILED_QUEUE_PRESERVED"&&P.original_artifact.conclusion==="failure");
check("actual_three_only_qualified",eq(P.expected_qualified_sources,actual.accepted)&&eq(P.expected_qualified_sources,actualDone.accepted)&&P.expected_qualified_sources.length===3);
check("actual13_no_provider_replay",P.expected_native_processes===13&&actual.native_processes===13&&actualDone.native_processes===13&&actual.provider_builds===0&&actual.provider_replays===0&&actualDone.final_shared_integrity_errors.length===0);
check("actual_original_map_pin",eq(P.actual_outcome_map,F.actual_outcome.pin));
check("actual_whole_queue_completion_pin",eq(P.aggregate_expectations.queue_completion,F.actual_queue_completion.pin)&&eq(P.aggregate_expectations.queue_result,actualDone.result));
check("actual_source_statuses",eq(P.source_expectations.map(x=>x.recorded_state),["ACCEPTED_FOUR_GATES","ACCEPTED_FOUR_GATES","ACCEPTED_FOUR_GATES","FAILED_CONSUMED","SKIPPED_DEPENDENCY"]));
for(let i=0;i<5;i++){const x=P.source_expectations[i],y=actual.source_outcomes[i];
 check("actual_source_receipts:"+i,x.source===y.source&&eq(x.expected_report,y.whole_native_report)&&eq(x.expected_completion,y.completion)&&eq(x.expected_consumption,y.consumption)&&x.expected_object===null);
 if(y.consumption){const m=obj("actual_marker_"+x.source);check("actual_marker_ready:"+i,eq(x.expected_ready,m.ready)&&eq(m.queue_started,P.aggregate_expectations.queue_started));}
}
check("actual_skipped_immutable_record",obj("actual_skipped").status==="SKIPPED_DEPENDENCY"&&obj("actual_skipped").consumption===null&&eq(obj("actual_skipped").blocked_by,[P.fixed_sources[3].source.git_blob]));
check("unknown_object_hashes_not_invented",P.source_expectations.every(x=>x.expected_object===null));
check("whole_copy_ready_pin",eq(P.aggregate_expectations.queue_ready,obj("actual_prepare_stdout").ready));
check("actual_diagnostic_pin_count",Object.keys(P.observed_member_pins).length===45&&P.outside_allowlist_diagnostics_preserved_in_archive.length===4);
for(const [role,pin]of Object.entries(P.observed_member_pins))check("actual_diagnostic_original_pin:"+role,actual.diagnostics.some(r=>eq(r.original,pin)));
check("selected_partial_checks_before_post",B.choose_and_bind.includes('qualified==plan["expected_qualified_sources"]')&&B.choose_and_bind.includes('queue["native_processes"]==plan["expected_native_processes"]')&&B.choose_and_bind.includes('bind_original(raw(role,True),want,"Root-bound original diagnostic "+role)'));
let old=F.disabled_baseline_controller.body;
for(const p of D.code_binding_from_disabled_baseline.patches){check("actual_binding_patch_single_site:"+p.before.slice(0,40),old.split(p.before).length===2);old=old.replace(p.before,p.after);}
check("actual_binding_forward_complete",old===C);
for(const p of [...D.code_binding_from_disabled_baseline.patches].reverse()){check("actual_binding_inverse_single_site:"+p.after.slice(0,40),old.split(p.after).length===2);old=old.replace(p.after,p.before);}
check("actual_binding_inverse_complete",old===F.disabled_baseline_controller.body);
check("disabled_template",A.status.startsWith("DISABLED_")&&A.expected_parent===null&&A.independent_peer===null&&eq(A.original_artifact,P.original_artifact));
for(const [key,want]of [["script",F.controller.pin],["plan",F.plan.pin],["workflow",F.workflow.pin]])check("activation_pin:"+key,eq(A[key],want));
check("all_write_contracts_exact",eq(A.write_policy,P.write_policy)&&eq(D.expanded_scope.maximum_posts_including_manifest,99)&&P.io_policy.git_blob_posts_maximum===99&&P.write_policy.maximum_original_roles===98);
check("original_unentered_failure_preserved",P.preceding_control_only_failure&&JSON.stringify(P.preceding_control_only_failure).includes("5424520604bf80ee5ac2002ad7e8ba6a4a4f9651"));
const literal=["need","serial","pin","NoRedirect","request","api","file_at","read_blob","download","save_local","member_pin","exact_pin","validate_members","bind_original","interrupted"];
for(const name of literal)check("literal_donor_function:"+name,B[name]===O[name]);
check("writer_inverse_only_attempt_cap",B.publish_one.replace("len(PUBLICATION_QUEUE)<=99","len(PUBLICATION_QUEUE)<=15")===O.publish_one);
check("archive_wrapper_comment_only",B.verified_original.replace("Read only the fixed original archive, including partial outcomes; no nested archive.","Read only the fixed successful original archive; no nested recovery archive.")===O.verified_original);
let wf=F.donor_workflow.body;
for(const [i,r]of D.workflow.replacements.entries()){check("workflow_edit_count:"+i,wf.split(r.before).length-1===r.count);wf=wf.split(r.before).join(r.after);}
check("workflow_full_forward",wf===W);
for(const r of [...D.workflow.replacements].reverse())for(const at of [...r.after_positions].reverse()){check("workflow_inverse_site:"+r.before.slice(0,24)+":"+at,wf.slice(at,at+r.after.length)===r.after);wf=wf.slice(0,at)+r.before+wf.slice(at+r.after.length);}
check("workflow_full_inverse",wf===F.donor_workflow.body);
check("bootstrap_source_pin",W.includes(JSON.stringify(F.controller.pin))&&W.includes("run: python3 -B publish_original_blobs.py "+F.controller.pin.git_blob));
check("controller_plan_pin",C.includes("PLAN_PIN=json.loads("+JSON.stringify(JSON.stringify(F.plan.pin))+")"));
check("unique_workflow_trigger",W.includes("research/checkpoints/root972-fixed-five-evidence-publish1/ACTIVATE.json")&&!W.includes("hosted1902d4-evidence-publish1"));
check("explicit_permissions",W.includes("contents: write\n  actions: read")&&eq(P.permissions,{contents:"write",actions:"read"}));
check("no_native_or_payload_execution",!/\b(?:subprocess|Popen|exec|eval|compile|os\.system|shutil|importlib)\s*\(/.test(C));
check("only_one_post_call",C.match(/method="POST"/g)?.length===1&&B.publish_one.includes('POST_URL=="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"'));
check("writer_exclusive_prewrite_record",B.publish_one.indexOf('save_local("publication/"')<B.publish_one.indexOf('POST_ATTEMPTS.append(attempt)')&&B.publish_one.indexOf('POST_ATTEMPTS.append(attempt)')<B.publish_one.indexOf('with urllib.request.build_opener'));
check("writer_full_readback",B.publish_one.includes("remote_raw=read_blob(expected)")&&B.publish_one.includes('need(remote_raw==raw,"Whole Git-blob readback differs")'));
check("writer_unknown_outcome_no_retry",B.publish_one.includes('"outcome_if_interrupted":"UNKNOWN_NO_RETRY"')&&C.includes('"UNKNOWN_OR_UNCONFIRMED_NO_RETRY"'));
check("single_artifact_download",B.download.includes('DOWNLOAD_CAPTURE["artifact_api_requests"]==1')&&B.main.match(/\bdownload\(\)/g)?.length===1);
check("signed_download_no_token",B.download.includes('urllib.request.Request(url),timeout=180')&&!B.download.includes('Request(url,headers'));
check("no_job_log_endpoint",!C.includes('"/logs"')&&!C.includes("get_job_logs")&&C.includes('"job_log_requests":0'));
check("unique_fresh_activation",B.guard.includes('GITHUB_RUN_ATTEMPT")=="1"')&&B.guard.includes('GITHUB_RUN_NUMBER")=="1"')&&B.guard.includes('len(diff["files"])==1')&&B.guard.includes('diff["files"][0]["status"]=="added"'));
check("exact_independent_review",B.guard.includes("PASS_FIXED_FIVE_ORIGINAL_BOUNDED_BLOB_PUBLICATION_REVIEW")&&B.guard.includes('peer["write_policy"]==WRITE_POLICY'));
check("disabled_before_original_api",B.guard.indexOf("bind_selected_plan(plan)")<B.guard.indexOf('api("/actions/runs/'));
check("new_contract_does_not_run_tests",P.io_policy.test_calls===0&&P.io_policy.native_calls===undefined&&P.io_policy.compiler_calls===0&&P.io_policy.provider_calls===0);
check("all_bytes_before_posts",B.main.indexOf("verified_original(original_raw,plan)")<B.main.indexOf("PREWRITE_AUTHORIZED=True")&&B.main.indexOf('all(pin(x["raw"])==x["original"] for x in queue)')<B.main.indexOf("PREWRITE_AUTHORIZED=True")&&B.main.indexOf("PREWRITE_AUTHORIZED=True")<B.main.indexOf("publish_one(index)"));
check("manifest_last",B.main.includes('queue.append({"roles":["manifest"]')&&B.main.includes('PUBLISHED[-1]["roles"]==["manifest"]'));
check("full_original_archive_preserved",B.main.includes('archive/FIXED_FIVE_VERIFIED_ORIGINAL.zip')&&C.includes('"original_archive_preserved":(OUT/"archive/FIXED_FIVE_VERIFIED_ORIGINAL.zip").is_file()'));
for(const [key,value]of Object.entries(P.io_policy))if(typeof value==="number"&&key!=="git_blob_posts_maximum"&&key!=="original_artifact_download_requests")check("zero_forbidden_io:"+key,value===0);
check("archive_bounds",P.limits.archive_entries===1024&&P.limits.archive_total_raw_bytes===134217728&&P.limits.member_raw_bytes===16777216&&P.limits.total_selected_original_bytes===33554432);
check("archive_safety_literal",B.validate_members.includes('Duplicate archive member')&&B.validate_members.includes('Symlink or special archive member')&&B.validate_members.includes('Archive file/parent collision')&&B.validate_members.includes('Noncanonical archive member path'));
check("partial_absence_not_nonentry",B.validate_leaf.includes("absence alone does not establish a source was never entered")&&B.choose_and_bind.includes("Missing files do not prove non-entry"));
check("skipped_fallback_without_file",B.validate_leaf.includes('(skipped is None or skipped==state)')&&F.native_runner.body.includes('POLICY.record_skip(states,source,"SKIPPED_QUEUE_ABORT",[])'));
check("unqualified_objects_never_posted",B.validate_leaf.includes('verified[prefix+role]["publish"]=False')&&B.choose_and_bind.includes('if r["publish"]'));
check("promotion_required",B.validate_leaf.includes('state["status"]=="ACCEPTED_FOUR_GATES" and promotion is not None')&&B.validate_leaf.includes('any(p==promotion for p in queue["promotions"])'));
check("original_aggregate_pins_required_for_objects",B.choose_and_bind.includes('require_raw_pin(plan["aggregate_expectations"]["queue_result"])')&&B.choose_and_bind.includes('require_raw_pin(plan["aggregate_expectations"]["queue_completion"])'));
check("original_integrity_before_object_qualification",B.choose_and_bind.includes('done["final_shared_integrity_errors"]==[]')&&B.validate_leaf.includes('report["final_input_integrity_errors"]==report["local_final_integrity_errors"]==[]'));
check("exact_object_aliases",B.validate_leaf.includes('raw("accepted_object")==raw("work_object")')&&B.validate_leaf.includes('objects[0]["component_accepted"] is True'));
check("all_stages_exact",B.validate_leaf.includes('[r["kind"] for r in report["stages"]]==STAGES[:len(report["stages"])]')&&B.validate_leaf.includes('row["label"]==label and row["log"]["path"]=="logs/"+label+".log"'));
check("per_leaf_events",B.validate_leaf.includes('row.get("query_outputs",0)==fixed["events"][i]'));
check("original_query_event_vectors",eq(P.fixed_sources.map(x=>x.events),[[1,0,2,1],[2,0,4,2],[2,0,4,2],[3,0,6,3],[2,0,4,2]]));
check("original_native_resource_limits",B.validate_leaf.includes('row["effective_limits"]["cpu_seconds"]==600')&&B.validate_leaf.includes('row["effective_limits"]["memory_bytes"]==8589934592')&&B.validate_leaf.includes('0<float(row["effective_limits"]["wall_seconds"])<=600'));
const order=P.fixed_sources.map(x=>x.source.git_blob);
check("five_source_order_literal",eq(order,S.targets.map(x=>x.source.git_blob))&&eq(order,NA.source_order)&&eq(order,HP.sources));
for(let i=0;i<5;i++){
 const f=P.fixed_sources[i],s=S.targets[i];check("source_selection_tuple:"+i,["source","module","files","spec","events","queue_dependencies"].every(k=>eq(f[k],s[k])));
 check("source_event_contract:"+i,eq(f.events,f.spec.ordered_native_events)&&f.spec.required_leaf_stage_count===4&&eq(f.spec.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
 check("source_original_disabled_spec:"+i,f.spec.enabled===false&&f.spec.source_status==="SOURCE_ONLY_UNCOMPILED");
 for(const [role,file]of Object.entries(f.files))check("source_file_pin:"+i+":"+role,eq(H.pin(I.files.native_selection.body),I.files.native_selection.pin)&&file.pin.bytes>=0&&/^[a-f0-9]{40}$/.test(file.pin.git_blob));
 check("only_preceding_dependencies:"+i,f.queue_dependencies.every(dep=>order.indexOf(dep)>=0&&order.indexOf(dep)<i));
}
check("dependency_order_exact",eq(P.fixed_sources.map(x=>x.queue_dependencies),[[],[],[],[],[order[2],order[3]]]));
check("no_trace_provider",S.trace_scope==="CONSUMPTION_ONLY_NOT_A_PROVIDER"&&!Object.keys(PP.providers).some(x=>x.endsWith(".EighthBoundaryTrace")));
check("original_provider_count",PP.provider_count===87&&PP.pending_provider_count===0&&Object.keys(PP.providers).length===87&&S.initial_provider_count===87);
for(const [key,row]of Object.entries(P.native_controls)){
 check("native_control_plan:"+key,eq(row.pin,HP.fresh[key]));
 check("native_control_final_review:"+key,eq(row.pin,NR[key]));
 check("native_control_adapter_review:"+key,eq(row.pin,AR[key]));
}
check("nine_controls_exact",Object.keys(P.native_controls).length===9);
for(const [k,n]of [["native_hosted_plan","native_hosted_plan"],["native_activation","native_activation"],["native_final_review","native_final_review"],["native_adapter_review","native_adapter_review"]])check("original_review_raw_pin:"+k,eq(P[k],F[n].pin));
check("original_hosted_acyclic_bindings",eq(HP.fresh.independent_adapter_peer,F.native_adapter_review.pin)&&eq(NA.independent_control_review,F.native_final_review.pin)&&eq(NA.plan,F.native_hosted_plan.pin));
check("original_review_statuses",NR.failed===0&&NR.status==="PASS_HOSTED_FIXED_FIVE_QUEUE_ENVELOPE_REVIEW"&&AR.failed===0&&AR.status==="PASS_FIXED_FIVE_QUEUE_ADAPTER_SELECTION_REVIEW");
check("frozen_native_contracts",N.status==="ROOT_FROZEN_FIXED_FIVE_QUEUE"&&N.execution_authorized===true&&G.status==="ROOT_FROZEN_FIXED_FIVE_SOURCE_ENTRIES"&&G.execution_authorized===true&&S.execution_authorized===true);
check("native_config_pin_links",eq(N.adapter_pin,P.native_controls.adapter.pin)&&eq(N.fresh_authority.pin,P.native_controls.guard.pin)&&eq(N.selection.pin,P.native_controls.selection.pin)&&eq(N.provider_plan.pin,P.native_controls.provider_plan.pin));
check("exact_original_preflights",eq(P.original_preflights.map(x=>x.count),[14,8,16,10])&&eq(HP.preflight.counts,[14,8,16])&&HP.preflight.transport_count===10);
check("pure_transport_report_links",B.choose_and_bind.includes('transport_tests["controller"]==activation["controller"]')&&B.choose_and_bind.includes('transport_tests["transport"]==hosted["original"]["transport_controller"]')&&B.validate_native_controls.includes('review["transport_tests"]==hosted["preflight"]["transport_pin"]'));
const root="fixed_five_native_queue_v1",context="local_firstentry_646137_v2/contexts/fixed_five_v1",out=P.native_evidence_profile.output_prefix+"ROOT_SUPPLIED_RUN";
const roles=[];
for(const [role,path]of Object.entries({queue_ready:context+"/QUEUE_READY.json",queue_started:root+"/QUEUE_STARTED.json",queue_result:root+"/evidence/QUEUE_RESULT.json",queue_completion:root+"/evidence/QUEUE_COMPLETION.json",queue_dispatch:out+"/QUEUE_DISPATCH_ONCE.json",queue_observation:out+"/QUEUE_OBSERVATION.json",queue_entry_process:out+"/fixed_queue_entry/PROCESS_RESULT.json",envelope_failure:out+"/ENVELOPE_FAILURE.json",transport:out+"/TRANSPORT.json",prepare_process:out+"/queue_copy_prepare/PROCESS_RESULT.json",prepare_stdout:out+"/queue_copy_prepare/STDOUT.txt",prepare_stderr:out+"/queue_copy_prepare/STDERR.txt",queue_entry_stdout:out+"/fixed_queue_entry/STDOUT.txt",queue_entry_stderr:out+"/fixed_queue_entry/STDERR.txt"}))roles.push({role,path});
for(const f of P.original_preflights){roles.push({role:f.directory+"_process",path:out+"/"+f.directory+"/PROCESS_RESULT.json"},{role:f.directory+"_stderr",path:out+"/"+f.directory+"/STDERR.txt"});}
for(const f of P.fixed_sources){
 const s=f.source.git_blob,b=root+"/evidence/"+s,m=f.module,pr=s+"/";
 for(const [role,name]of [["report","LEAN_VERIFICATION.json"],["completion","COMPLETION.json"],["ready","READY.json"],["promotion","PROMOTION.json"],["skipped","SKIPPED.json"],["control_failure","QUEUE_CONTROL_FAILURE.txt"],["local_exception","LOCAL_EXCEPTION.txt"],["rejected_object_removal","REJECTED_OBJECT_REMOVAL.json"]])roles.push({role:pr+role,path:b+"/"+name});
 roles.push({role:pr+"source_consumption",path:"local_first_entry_consumption/"+s+".json"});
 for(const [kind,suf]of [["compile","compile"],["default_replay","default_same_object_replay"],["imported_axiom_audit","imported_axiom_audit"],["full_literal_audit","full_literal_audit"]])roles.push({role:pr+"stage_"+kind,path:b+"/logs/01_"+m+"_"+suf+".log"});
 roles.push({role:pr+"accepted_object",path:b+"/objects/"+m.replaceAll(".","/")+".olean"},{role:pr+"work_object",path:context+"/work/objects/"+m.replaceAll(".","/")+".olean"});
}
roles.push({role:"staged_transport_tests",path:out+"/STAGED_TRANSPORT_TESTS.json"});
check("fixed_role_count",roles.length===98&&new Set(roles.map(x=>x.role)).size===98&&new Set(roles.map(x=>x.path)).size===98);
for(const row of roles)check("fixed_role_safe:"+row.role,!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.includes(":")&&row.path.split("/").every(x=>x&&x!=="."&&x!==".."));
check("fixed_per_leaf_role_count",P.fixed_sources.every(x=>roles.filter(r=>r.role.startsWith(x.source.git_blob+"/")).length===15));
check("all_native_auxiliary_roles",Object.keys(P.native_controls).length+4+P.fixed_sources.reduce((n,x)=>n+Object.keys(x.files).length,0)===43);
function pick(names,suffix){if(suffix.startsWith("/")||suffix.includes("\\")||suffix.includes(":")||suffix.split("/").some(x=>!x||x==="."||x===".."))throw Error("unsafe");const m=names.filter(x=>x===suffix||x.endsWith("/"+suffix));if(m.length>1)throw Error("ambiguous");return m[0]??null;}
function rejects(fn){try{fn();return false;}catch{return true;}}
const suf=roles[0].path;
check("suffix_exact",pick([suf],suf)===suf);
check("suffix_full_common_parent",pick(["workspace/scratch/5c8c105226cc/"+suf],suf)==="workspace/scratch/5c8c105226cc/"+suf);
check("suffix_no_substring",pick(["prefix"+suf],suf)===null);
check("suffix_absence_is_observation",pick([],suf)===null);
check("suffix_ambiguous_rejected",rejects(()=>pick([suf,"another/"+suf],suf)));
for(const s of ["../a","a//b","/absolute","a\\b","a:b","a/./b"])check("suffix_unsafe_rejected:"+s,rejects(()=>pick([],s)));
const pin={bytes:16777216,sha256:"a".repeat(64),git_blob:"b".repeat(40)};
let total=0;
for(const [i,r]of [...roles,{role:"manifest"}].entries()){
 const line="P196_FIXED_FIVE_BLOBS_MEMBER "+JSON.stringify({index:i,roles:[r.role],original:pin,whole_readback_verified:true})+"\n";
 total+=line.length;check("bounded_member_line:"+i,line.length<=16384);
}
check("bounded_full_terminal_projection",total+16384<=65536,{member_bytes:total,reserve:16384,total:total+16384});
check("runtime_prewrite_projection_check",B.main.indexOf("projection_bytes+16384<=MAX_LOG_BYTES")<B.main.indexOf("PREWRITE_AUTHORIZED=True"));
function eligible(x){return x.four_pass&&x.qualified&&x.accepted_state&&x.promotion&&x.integrity&&x.object_aliases&&x.dependencies;}
const valid={four_pass:true,qualified:true,accepted_state:true,promotion:true,integrity:true,object_aliases:true,dependencies:true};
check("fixture_original_qualified_object",eligible(valid));
for(const key of Object.keys(valid))check("fixture_unqualified_object_rejected:"+key,!eligible({...valid,[key]:false}));
check("fixture_partial_independent_prefix_retained",eligible(valid)&&!eligible({...valid,four_pass:false}));
check("fixture_skipped_no_new_acceptance",!eligible({...valid,accepted_state:false,four_pass:false,promotion:false}));
const failures=results.filter(x=>!x.passed);
return {schema:"p196.fixed-five-actual-partial-publisher-author-checks.v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY_DISABLED_PUBLISHER",
passed:results.length-failures.length,failed:failures.length,checks:results,source_identity:F.controller.pin,plan_identity:F.plan.pin,
write_scope:P.write_policy,allowlist:roles,python:"NOT_RUN",archive_requests:0,job_log_requests:0,native_calls:0,provider_calls:0,
qualification:"Executed JavaScript source, exact identity/inverse, original-control joins and bounded structural policy fixtures only. No Python, archive, native or accepted-provider evaluation was executed."};
