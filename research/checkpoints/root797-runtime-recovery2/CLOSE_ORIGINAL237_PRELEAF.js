async function closeOriginal237Preleaf(){
const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),key="root237_preleaf_failure_closure",json=x=>JSON.stringify(x,null,2)+"\n";
if(load(key+"_published"))return load(key+"_published");
if(load(key+"_candidate"))throw Error("Resume existing closure publication");
if(!load(key+"_prepared")){
 const c=load("root237_external_complete_carrier"),delivery=load("root237_external_recovery_receipt"),r=load("root237_original_failed_receipt"),raw=load("root237_original_failed_receipt_raw"),b=load("root237_native_run_binding"),all=load("root237_original_all13_files"),rows=[];
 const check=(name,pass)=>{rows.push({name,pass:!!pass});if(!pass)throw Error(name);};
 check("whole thirteen original records",c.records.length===13&&Object.keys(all).length===13&&delivery.original_records.length===13);
 for(const x of c.records){const p=H.fingerprint(x.raw_utf8),q=delivery.original_records.find(y=>y.path===x.path);check("whole original record "+x.path,q&&p.bytes===x.identity.bytes&&p.sha256===x.identity.sha256&&p.git_blob_sha1===x.identity.git_blob&&p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob_sha1===q.git_blob);}
 check("complete carrier bound",H.fingerprint(load("root237_external_complete_carrier_raw")).git_blob_sha1===delivery.complete.git_blob);
 check("raw receipt exact",all["LEAN_VERIFICATION.json"]===raw);
 check("archive identity from original upload and recovered ZIP",b.artifact_id===delivery.archive.artifact_id&&b.artifact_bytes===c.archive.bytes&&b.artifact_bytes===delivery.archive.bytes&&b.artifact_sha256===c.archive.sha256&&b.artifact_sha256===delivery.archive.sha256);
 check("run job head binding",c.run_id===b.run_id&&c.job_id===b.job_id&&c.head===b.head&&delivery.head===b.head&&r.github.GITHUB_SHA===b.head&&String(b.run_id)===r.github.GITHUB_RUN_ID);
 const consumed=JSON.parse(all["control/ACTIVATION_CONSUMED.json"]),act=JSON.parse(all["control/ACTIVATION.json"]);
 check("original consumed activation exact",consumed.actual_commit===b.head&&consumed.run_id===String(b.run_id)&&consumed.activation_id===r.activation_id&&consumed.activation_sha256===H.fingerprint(all["control/ACTIVATION.json"]).sha256);
 check("original task actor fence1",r.task.agentNumber===797&&r.task.owner==="bowen"&&r.task.fence===1&&r.task.taskId===load("root237_native_claim").task.taskId);
 check("source and full audit unchanged",H.fingerprint(all["source/OneEightLow111ThirteenCompleteSuccessor.lean"]).git_blob_sha1==="f08349d1197e8144879edb1d56503926bfd41e9e"&&H.fingerprint(all["source/OneEightLow111ThirteenCompleteSuccessorAudit.lean"]).git_blob_sha1==="27388573e77d3b027356844cd71e484deeddb5fd");
 check("original current controls exact",H.fingerprint(all["control/HOSTED_RUNNER.py"]).git_blob_sha1==="aac0f1a377e3141be5a3a08183edb959141837d2"&&H.fingerprint(all["control/WORKFLOW.yml"]).git_blob_sha1==="e0a9de4f985a6fb8dab16577473df7139dd55576"&&H.fingerprint(all["control/CURRENT_CONTROL_REVIEW.json"]).git_blob_sha1==="b312d6f451c4bc39556ed3c2da2e70bb11a19b93");
 check("actual pre-Lean failure",r.status==="FAILED_PARTIAL_0_ADMITTED"&&r.failure.error_type==="HTTPError"&&r.failure.error==="HTTP Error 429: Too Many Requests"&&r.failure.traceback.includes("self.restore_providers(objects)"));
 check("zero controlled and P196 subprocesses",r.controlled_subprocesses_started===0&&r.p196_verification_subprocesses_started===0&&r.stages.length===0);
 check("zero admitted or verified prefix",r.accepted_modules.length===0&&r.component_verified_prefix.length===0&&r.canonical_pool_admission===false&&r.modules.length===1&&r.modules[0].status==="UNRUN");
 check("zero provider proof repeats",r.accepted_provider_replays_started===0&&r.accepted_provider_stage_reruns_started===0&&r.accepted_source_recompilations_started===0);
 const failed=r.downloads.filter(x=>x.status!=="COMPLETE");
 check("one observed incomplete same URL",failed.length===1&&failed[0].status==="INCOMPLETE"&&failed[0].url===delivery.failed_download.url);
 check("exact original charge literal",raw.includes('"current_runner_charge_ns": 35092439403')&&r.current_runner_charge_seconds==="35.092439403"&&delivery.charge_ns_decimal==="35092439403"&&delivery.charge_seconds_decimal===r.current_runner_charge_seconds);
 check("unknown old total retained",r.all_column50_seconds===null&&r.old70705_status==="INTERRUPTED_UNKNOWN"&&r.unknown_historical_remainder==="UNQUANTIFIED");
 check("copy only recovery",c.native_calls_by_collector===0&&delivery.collector_native_invocations===0&&delivery.source_or_controller_changes===0);
 const ledger=load("root516_current_prior_accounting"),cp=load("root516_current_checkpoint");
 check("unique run not previously charged",!ledger.unique_native237_failed_reconciliation&&!Object.entries(ledger).some(([k,v])=>k.includes("reconciliation")&&v?.run_id===b.run_id));
 const before=ledger.all_column50_known_lower_bound_seconds;
 function add(a,b){const [ai,af=""]=a.split("."),[bi,bf=""]=b.split("."),n=Math.max(af.length,bf.length),q=10n**BigInt(n),z=BigInt(ai)*q+BigInt(af.padEnd(n,"0")||"0")+BigInt(bi)*q+BigInt(bf.padEnd(n,"0")||"0");return String(z/q)+"."+String(z%q).padStart(n,"0");}
 const after=add(before,r.current_runner_charge_seconds),root="research/checkpoints/original-native237-full-preleaf-failure";
 const cost={schema:"p196-root797-unique-original237-preleaf-cost-v1",run_id:b.run_id,job_id:b.job_id,head:b.head,status:"HTTP429_PRE_LEAN_ZERO_ADMISSION",whole_original_charge_seconds:r.current_runner_charge_seconds,whole_original_charge_ns_decimal:delivery.charge_ns_decimal,known_lower_before:before,known_lower_after:after,counted_once:true,native_stage_count:0,provider_proof_repeats:0,original_cumulative_reported_not_added:r.all_column50_known_lower_bound_seconds,exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",copy_only_recovery:"agent832; no native stage and no fabricated transport duration"};
 const intake={schema:"p196-root797-complete-original237-preleaf-intake-v1",status:"COMPLETE_ORIGINAL_PRELEAF_FAILURE_ZERO_ADMISSION",original_run:b.run_id,original_job:b.job_id,original_head:b.head,archive:delivery.archive,receipt:H.fingerprint(raw),record_count:13,checks:rows,failed_download:delivery.failed_download,response_headers:"NOT_RECORDED; Retry-After unknown",whole_original_charge_seconds:r.current_runner_charge_seconds,source_compilation:"UNRUN",default_same_object_replay:"UNRUN",full_literal_audit:"UNRUN",admitted_modules:[],canonical_pool_admission:false,global_p196:"UNRESOLVED"};
 const files={};for(const [p,body]of Object.entries(all))files[root+"/original/"+p]=body;
 files[root+"/ACTUAL_JOB_STDOUT.log"]=load("root237_actual_job_stdout");
 files[root+"/RUN_BINDING.json"]=json(b);
 files[root+"/EXTERNAL_COPY_ONLY_RECEIPT.json"]=load("root237_external_recovery_receipt_raw");
 files[root+"/ROOT_FULL_FAILURE_INTAKE.json"]=json(intake);
 files[root+"/UNIQUE_NATIVE_COST.json"]=json(cost);
 ledger.unique_native237_failed_reconciliation=cost;ledger.all_column50_known_lower_bound_seconds=after;ledger.known_lower_bound_seconds=after;
 ledger.current_other_in_flight_runs=(ledger.current_other_in_flight_runs||[]).filter(x=>x.scope!=="237"&&x.run_id!==b.run_id);
 ledger.pending_unadded_run_ids=(ledger.pending_unadded_run_ids||[]).filter(x=>x!==b.run_id);
 cp.original237_full_failure_closed={status:intake.status,intake_path:root+"/ROOT_FULL_FAILURE_INTAKE.json",cost,admitted:false,publication:"SELF_AT_PUBLICATION"};
 cp.pending_actual_runs=(cp.pending_actual_runs||[]).filter(x=>x.scope!=="237"&&x.run_id!==b.run_id);
 cp.known_current_lower_bound_seconds=after;cp.p196_status="UNRESOLVED";cp.coordination_cursor=load("root198_serotine_cursor");
 files["research/checkpoints/root516-current/CHECKPOINT.json"]=json(cp);
 files["research/checkpoints/root516-current/ACCOUNTING.json"]=json(ledger);
 files["research/checkpoints/root797-runtime-recovery2/CLOSE_ORIGINAL237_PRELEAF.js"]=load("root797_close_original237_preleaf_code")+"\n";
 store("root516_current_prior_accounting",ledger);store("root516_current_checkpoint",cp);store("root198_current_known_lower_bound",after);
 store("root237_original_failed_intake",intake);store("root237_full_failure_unique_cost",cost);store(key+"_prepared",{files,intake,cost,root});
}
const p=load(key+"_prepared"),pub=await eval("("+load("root797_publish_reviewed_files_recovered_code")+")")(key,p.files,"p196: preserve all thirteen original237 records and close pre-Lean429 cost once");
const cp=load("root516_current_checkpoint");cp.original237_full_failure_closed.publication=pub.commit;store("root516_current_checkpoint",cp);store("root237_full_failure_publication",pub);
return{...pub,checks:p.intake.checks.length,whole_charge:p.cost.whole_original_charge_seconds,known_lower:p.cost.known_lower_after};
}
