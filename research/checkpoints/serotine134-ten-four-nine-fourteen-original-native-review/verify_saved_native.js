function reviewSavedNative(I,H) {
"use strict";
const checks=[];
const sorted=x=>Array.isArray(x)?x.map(sorted):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x);
const same=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const expectedIdentity={head:"4cd81e2d6d8ecc287cb7070b780236feed7acff5",run_id:51920114136,job_id:160525129956,run_attempt:1};
const evidencePins={
 acceptance:{bytes:101454,git_blob:"2bd47cade9f321d30ec52221b0a0964b86c887bd",sha256:"3648f1d40079883ee5c21a05744c0ded4e33a2f4a1126937120a7311a07cd7de"},
 log:{bytes:66401,git_blob:"cb387b49886539f2ab4718b7d5c7fd1911318190",sha256:"bf0c773ab5d4802214ef0f043dc381c7f1d4ab956ff94fa93caf1a674ca8b172"}
};
for(const role of ["acceptance","log"])ck("saved_"+role+"_full_identity",same(H(I[role].content),evidencePins[role]));
const R=JSON.parse(I.acceptance.content),S=I.expected_scope,T=S.targets;
const lines=I.log.content.split("\n").map((line,i)=>{const m=line.match(/^(\d{4}-\d\d-\d\dT\S+Z) (.*)$/);return {line:i+1,timestamp:m?m[1]:null,text:m?m[2]:line};});
const parse=(prefix)=>lines.filter(l=>l.text.startsWith(prefix)).map(l=>({...l,record:JSON.parse(l.text.slice(prefix.length))}));
const stageLines=parse("R95_HEAD117_STAGE "),acceptedLines=parse("R95_HEAD117_MODULE_ACCEPTED ");
const stages=stageLines.map(x=>x.record),accepted=acceptedLines.map(x=>x.record),root=R.root_original_transcript_review;
ck("exact_original_identity",same(R.identity,expectedIdentity));
ck("saved_head_in_checkout",lines.some(x=>x.text===expectedIdentity.head));
ck("saved_status",R.status==="FULL5_STANDALONE_ACCEPTED"&&R.native_conclusion==="success");
ck("fixed_scope_cardinality",S.new_module_count===3&&S.new_endpoint_count===5&&S.new_native_stages===9&&S.old_module_count===1);
ck("full_stage_and_module_cardinality",stages.length===9&&accepted.length===3&&new Set(stages.map(x=>x.name)).size===9);
ck("exact_stage_order",same(stages.map(x=>x.name),T.flatMap((_,i)=>["compile","replay","audit"].map(kind=>String(i+1).padStart(2,"0")+"-"+kind))));
ck("saved_root_stage_records_exact",same(stages,root.stages));
ck("saved_root_accepted_records_exact",same(accepted,root.accepted));
ck("root_record_identity_and_log",same(root.identity,expectedIdentity)&&root.terminal_log_sha256===evidencePins.log.sha256);
ck("root_reported_check_accounting",root.checks.length===159&&root.checks.every(x=>x.pass===true)&&root.checks_passed===159&&root.checks_failed===0);
ck("root_acceptance_partition",root.full_cohort_native_acceptance===true&&root.native_stage_count===9&&root.accepted_module_count===3&&root.accepted_endpoint_count===5&&root.failed_stages.length===0);
const freezeKeys=["status","activation_base","root_control_review","independent_control_review"];
ck("frozen_scope_only_authorized_fields_changed",same(Object.fromEntries(Object.entries(R.frozen_scope).filter(([k])=>!freezeKeys.includes(k))),Object.fromEntries(Object.entries(S).filter(([k])=>!freezeKeys.includes(k)))));
ck("frozen_scope_state_and_parent",R.frozen_scope.status==="FROZEN"&&R.frozen_scope.activation_base==="7210aeb8e0ed0c1c64dba7bd1df3db1388fc3000");
ck("exact_runtime_core",R.frozen_scope.source_commit==="e724ea52f077aa19eed54b3d1229d6e1746d3b85");
ck("independent_control_report_full_pin",same(H(I.control_review.content),{bytes:22045,git_blob:"0e39fb4cb3a890fe91dea9d7c252e7cc5bbf616c",sha256:"3484ef3879add8f761d0b9e509000cd8e91dbc166db12e4febae75f10ab897c5"}));
const CR=JSON.parse(I.control_review.content);
ck("control_review_matches_frozen_binding",R.frozen_scope.independent_control_review.commit===I.control_review.commit&&R.frozen_scope.independent_control_review.path===I.control_review.path&&R.frozen_scope.independent_control_review.sha256===H(I.control_review.content).sha256&&CR.reviewed_commit===S.source_commit);
ck("current_controller_full_pin",same(H(I.controller.content),{bytes:46027,git_blob:"8f442ddbc3a80684331e2cde7a6a1241c3f55c32",sha256:"fd9bfa564205a4b4a4e60e77d9a3d2fb96a2b5660cfc414e1579993edbc39f2e"}));
ck("current_summary_counts_fixed",I.controller.content.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
ck("receipt_serialization_contract",I.controller.content.includes('json.dumps(value,indent=2,sort_keys=True)+"\\n"')&&I.controller.content.includes('print("R95_HEAD117_STAGE "+json.dumps({"name":name,**receipt}),flush=True)'));
const old=JSON.parse(I.original_bindings.content);
const oldObject=old.foundation_acceptance.expected_entry.files.find(x=>x.path.endsWith(".olean"));
const Foundation="P196.Foundations.LychrelDigitSums";
ck("original_foundation_metadata_pin",same(H(I.original_bindings.content),I.original_bindings.pin));
ck("only_foundation_selected",same(old.selected_old_modules,[Foundation])&&old.old_module_builds===0&&old.old_module_replays===0);
const expectedDependency={[Foundation]:{bytes:oldObject.bytes,sha256:oldObject.sha256}};
ck("foundation_object_expected",same(expectedDependency[Foundation],{bytes:13922984,sha256:"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"}));
ck("complete_full_type_inventory_count",R.full_type_inventory.new_module_count===3&&R.full_type_inventory.new_endpoint_count===5&&R.full_type_inventory.modules.length===3);
function endType(text,start){let depth=0;for(let i=start;i<text.length-1;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":=")return i;}throw Error("Type terminator absent");}
function publicType(text,fqn){const short=fqn.split(".").pop(),re=new RegExp("^theorem "+short+"(?=\\s)","gm"),m=[...text.matchAll(re)];if(m.length!==1)throw Error("Unexpected theorem multiplicity");const start=m[0].index+m[0][0].length;return text.slice(start,endType(text,start));}
function auditTypes(text){return [...text.matchAll(/^example(?=\s)/gm)].map(m=>{const start=m.index+m[0].length;return text.slice(start,endType(text,start));});}
const typePins=[],targetRecords=[];
for(let i=0;i<T.length;i++){
 const t=T[i],x=I.targets[i],a=accepted[i],inv=R.full_type_inventory.modules[i],peer=JSON.parse(x.review.content);
 const sp=H(x.source.content),ap=H(x.audit.content),rp=H(x.review.content);
 ck("target_"+i+"_source_full_pin",same(sp,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
 ck("target_"+i+"_audit_full_pin",same(ap,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
 ck("target_"+i+"_genuine_peer_full_pin",same(rp,{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
 ck("target_"+i+"_peer_origins",peer.reviewed_commit===t.source_origin_commit&&t.audit_origin_commit===t.source_origin_commit);
 ck("target_"+i+"_only_foundation_import",same([...x.source.content.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]),[Foundation]));
 ck("target_"+i+"_audit_exact_import",same([...x.audit.content.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]),[t.module]));
 ck("target_"+i+"_ordered_inventory",inv.module===t.module&&same(inv.endpoints,t.endpoints));
 ck("target_"+i+"_source_print_literals",same([...x.source.content.matchAll(/^#print axioms\s+([^\s]+)\s*$/gm)].map(m=>m[1]),t.endpoints));
 ck("target_"+i+"_audit_print_literals",same([...x.audit.content.matchAll(/^#print axioms\s+([^\s]+)\s*$/gm)].map(m=>m[1]),t.endpoints));
 const aud=auditTypes(x.audit.content);
 ck("target_"+i+"_full_audit_count",aud.length===t.endpoints.length&&a.explicit_imported_types===t.endpoints.length);
 for(let j=0;j<t.endpoints.length;j++){
  const e=t.endpoints[j],sr=publicType(x.source.content,e),ar=aud[j];
  ck("target_"+i+"_endpoint_"+j+"_complete_raw_inventory",sr===inv.raw_public_types[e]&&ar===inv.raw_expanded_types[e]);
  ck("target_"+i+"_endpoint_"+j+"_complete_trimmed_type_equality",sr.trim()===ar.trim()&&sr.trim()===inv.full_public_types[e]&&ar.trim()===inv.full_expanded_types[e]);
  ck("target_"+i+"_endpoint_"+j+"_genuine_peer_type_equality",sr.trim()===peer.full_public_types[e]&&ar.trim()===peer.full_expanded_types[e]);
  ck("target_"+i+"_endpoint_"+j+"_explicit_application",x.audit.content.includes(e));
  typePins.push({module:t.module,endpoint:e,full_type:H(sr.trim()),raw_public:H(sr),raw_audit:H(ar),comparison:"exact complete text after trim"});
 }
 ck("target_"+i+"_accepted_module_and_endpoint_identity",a.status==="STANDALONE_ACCEPTED_MODULE"&&a.module===t.module&&same(a.endpoints,t.endpoints));
 ck("target_"+i+"_accepted_source_origin_and_runtime_identity",a.source_commit===expectedIdentity.head&&a.original_source_packet_commit===S.source_commit&&a.source_sha256===t.source_sha256&&a.source_bytes===t.source_bytes);
 ck("target_"+i+"_object_well_formed",Number.isSafeInteger(a.object.bytes)&&a.object.bytes>0&&/^[0-9a-f]{64}$/.test(a.object.sha256));
 ck("target_"+i+"_only_three_pass_receipts",a.stage_receipts.length===3&&same(a.stage_receipts.map(x=>x.name),["compile","replay","audit"].map(k=>String(i+1).padStart(2,"0")+"-"+k))&&a.stage_receipts.every(x=>x.status==="PASS"));
 ck("target_"+i+"_no_old_execution_or_canonical_credit",a.old_module_builds===0&&a.old_module_replays===0&&a.old_mathematical_credit===0&&!a.canonical_verifier_invoked&&!a.ledger_written&&a.trace===null&&a.canonical_replay_key===null);
 targetRecords.push({module:t.module,source_origin:{commit:t.source_origin_commit,path:t.source_origin_path,...sp},audit_origin:{commit:t.audit_origin_commit,path:t.audit_origin_path,...ap},source_review:t.original_source_review,object:a.object,endpoints:a.endpoints,trace:a.trace,canonical_replay_key:a.canonical_replay_key,checker:a.checker});
}
const expectedSources=Object.fromEntries(T.map(t=>[t.module,t.source_sha256]));
const work="/home/runner/work/_temp/r95-ten-four-nine-fourteen-work";
const runtime=work+"/runtime-extraction/runtime";
const context=work+"/context";
const strictFlags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
const expectedChecker={path:runtime+"/checker/.lake/build/bin/lean4checker",sha256:"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"};
const contextSHA="aad8edbda554eeda23e6fdd3bb9727f065ccd320796d04246ec677179e0c069b";
const outputEvidence=[],receiptEvidence=[],axiomEvidence=[];
let previousAggregate=0,previousMarkerLine=0;
for(let j=0;j<stages.length;j++){
 const r=stages[j],i=Math.floor(j/3),t=T[i],a=accepted[i],sl=stageLines[j],kind=["compile","replay","audit"][j%3];
 ck(r.name+"_pass_exit_conditions",r.status==="PASS"&&r.returncode===0&&!r.timed_out&&!r.interrupted&&r.failure===null&&!r.warning_seen);
 ck(r.name+"_stage_identity",r.module===t.module&&r.kind===kind);
 let cmd;
 const mp=t.module.replaceAll(".","/");
 if(kind==="compile")cmd=[runtime+"/toolchain/bin/lean",...strictFlags,"-o",mp+".olean",mp+".lean"];
 if(kind==="audit")cmd=[runtime+"/toolchain/bin/lean",...strictFlags,"ImportedAudit"+(i+1)+".lean"];
 if(kind==="replay")cmd=[expectedChecker.path,"-v",t.module];
 ck(r.name+"_exact_command",same(r.command,cmd));
 ck(r.name+"_single_thread_environment",r.cwd===context&&r.environment.LEAN_PATH===context&&r.environment.LEAN_SYSROOT===runtime+"/toolchain"&&r.environment.PATH===runtime+"/toolchain/bin:/bin:/usr/bin"&&r.environment.LC_ALL==="C"&&r.environment.LEAN_NUM_THREADS==="1"&&r.environment.KERNEL_REPLAY_JOBS==="1"&&r.environment.KERNEL_REPLAY_BATCH_SIZE==="1");
 ck(r.name+"_resource_receipt",same(r.cpu_affinity,[0])&&r.address_space_limit_bytes===8589934592);
 ck(r.name+"_bounded_monotone_times",r.elapsed_seconds>0&&r.elapsed_seconds<1200&&r.aggregate_wall_seconds>=previousAggregate&&r.aggregate_wall_seconds<1200&&r.aggregate_wall_seconds>=r.elapsed_seconds);
 previousAggregate=r.aggregate_wall_seconds;
 ck(r.name+"_all_source_bytes_stable",same(r.source_hashes_before,expectedSources)&&same(r.source_hashes_after,expectedSources));
 const before=Object.fromEntries(T.map((tt,k)=>[tt.module,(k<i||(k===i&&kind!=="compile"))?accepted[k].object:null]));
 const after=Object.fromEntries(T.map((tt,k)=>[tt.module,k<=i?accepted[k].object:null]));
 ck(r.name+"_fresh_compile_and_same_object_maps",same(r.object_hashes_before,before)&&same(r.object_hashes_after,after));
 ck(r.name+"_old_dependency_context_stable",r.dependency_context_sha256===contextSHA&&a.dependency_context_sha256===contextSHA&&same(r.direct_dependency_bindings,expectedDependency));
 ck(r.name+"_same_checker_binding",same(a.checker,expectedChecker));
 let start=sl.line-1;
 while(start>0){const prev=lines[start-1].text;if(prev.startsWith("R95_HEAD117_STAGE ")||prev.startsWith("R95_HEAD117_MODULE_ACCEPTED ")||prev==="##[endgroup]")break;start--;}
 const raw=lines.slice(start,sl.line-1).map(x=>x.text).join("\n"),rawPin=H(raw);
 ck(r.name+"_saved_output_bytes_hash_exact",rawPin.sha256===r.log_sha256);
 ck(r.name+"_no_process_failure_markers",!/(?:sorryAx|error:|warning:|INTERNAL PANIC|out of memory|maximum recursion depth)/i.test(raw));
 const {name,...receipt}=r;
 const serialized=JSON.stringify(sorted(receipt),null,2)+"\n",receiptPin=H(serialized),expectedReceipt=a.stage_receipts.find(x=>x.name===name);
 ck(r.name+"_serialized_receipt_digest_exact",receiptPin.sha256===expectedReceipt.sha256);
 outputEvidence.push({name,source_log_lines:{first:start+1,last:sl.line-1},...rawPin,receipt_log_sha256:r.log_sha256});
 receiptEvidence.push({name,...receiptPin,accepted_receipt_sha256:expectedReceipt.sha256});
 if(kind==="replay"){
  ck(r.name+"_official_replay_output",raw==="replaying "+t.module+"\n");
 }else{
  const re=/'([^']+)' depends on axioms: \[([\s\S]*?)\]/g;
  const matches=[...raw.matchAll(re)],observed=matches.map(m=>({endpoint:m[1],axioms:m[2].split(",").map(x=>x.trim()).filter(Boolean).sort()}));
  ck(r.name+"_full_ordered_axiom_output",same(observed.map(x=>x.endpoint),t.endpoints)&&raw.replace(re,"").trim()==="");
  ck(r.name+"_only_standard_axioms",observed.every(x=>same(x.axioms,["Classical.choice","Quot.sound","propext"])&&same(x.axioms,a.observed_axioms[x.endpoint])));
  axiomEvidence.push({name,observed});
 }
 ck(r.name+"_transcript_chronology",sl.line>previousMarkerLine&&sl.timestamp!==null);
 previousMarkerLine=sl.line;
}
for(let i=0;i<3;i++){
 const compile=stageLines[3*i],audit=stageLines[3*i+2],accept=acceptedLines[i];
 ck("target_"+i+"_acceptance_after_full_three_stages",accept.line>audit.line&&compile.line<audit.line&&(i===2||accept.line<stageLines[3*(i+1)].line));
 ck("target_"+i+"_compile_audit_axioms_equal",same(axiomEvidence.find(x=>x.name===stages[3*i].name).observed,axiomEvidence.find(x=>x.name===stages[3*i+2].name).observed));
}
const clean=I.log.content.replace(/\x1b\[[0-9;]*m/g,"");
ck("actual_workflow_resource_commands",clean.includes("ulimit -v 8388608")&&clean.includes("ulimit -s 65536")&&clean.includes("ulimit -t 1200")&&clean.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200')&&clean.includes("set -o pipefail"));
ck("no_lean_process_failed",!lines.some(x=>/##\[error\]|Process completed with exit code [1-9]/.test(x.text)));
ck("all_original_artifacts_remain_unread",R.artifacts.length===3&&R.artifacts.every(x=>x.acquisition==="UNREAD"&&x.request_count===0));
for(const a of R.artifacts){
 ck("artifact_"+a.id+"_original_identity",a.workflow_run.id===expectedIdentity.run_id&&a.workflow_run.head_sha===expectedIdentity.head&&a.workflow_run.head_branch===S.activation_branch);
 ck("artifact_"+a.id+"_uploader_metadata_exact",lines.some(x=>x.text===a.name+".zip successfully finalized. Artifact ID "+a.id||x.text==="Artifact "+a.name+".zip successfully finalized. Artifact ID "+a.id)&&lines.some(x=>x.text==="Artifact "+a.name+" has been successfully uploaded! Final size is "+a.size_in_bytes+" bytes. Artifact ID is "+a.id)&&lines.some(x=>x.text==="SHA256 digest of uploaded artifact zip is "+a.digest.slice(7)));
}
ck("root_original_log_acquisition_closed_once",R.original_log.acquisition==="ACQUIRED_ONCE_CLOSED"&&R.original_log.requests===1&&R.original_log.sha256===evidencePins.log.sha256&&R.original_log.bytes===66401&&R.original_log.path===I.log.path);
ck("no_old_proof_or_canonical_reexecution",R.old_compilations===0&&R.old_replays===0&&R.canonical_verifier_invoked===false&&R.canonical_ledger_written===false);
ck("native_not_object_custody",R.raw_object_archive_intake==="PENDING_NOT_INFERRED_FROM_NATIVE_RECEIPT");
ck("no_original196_resolution_or_occurrence_claim",R.original196_status==="UNDECIDED"&&root.original196_status==="UNRESOLVED"&&R.mathematical_conclusion.global_resolution===false&&R.mathematical_conclusion.occurrence_claim===false);
ck("current_source_scope_exclusions_preserved",R.scope_exclusions.some(x=>x.includes("FourSeventeen"))&&R.scope_exclusions.some(x=>x.includes("FiveTwoSeven")));
ck("reviewer_authorship_disclosed",I.authorship.authored_target_index===1&&I.authorship.authored_module===T[0].module&&I.authorship.independent_math_review.includes("3b3c955"));
return {schema:"p196-r134-saved-native-transcript-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
 identity:expectedIdentity,modules:targetRecords,type_pins:typePins,output_evidence:outputEvidence,receipt_evidence:receiptEvidence,axiom_evidence:axiomEvidence,
 resources:{cpu_affinity:[0],address_space_limit_bytes:8589934592,wall_limit_seconds:1200,final_aggregate_wall_seconds:previousAggregate},
 stage_times:stages.map(x=>({name:x.name,elapsed_seconds:x.elapsed_seconds,aggregate_wall_seconds:x.aggregate_wall_seconds})),
 retained_scope:{new_modules:3,public_endpoints:5,new_native_stages:9,old_modules:1},
 limitations:["Saved transcript/receipt review; no artifact bytes or original endpoint acquisition.","Reviewer authored first source. Its mathematical independence is supplied by the genuine Incoming source review, not this report.","Object identities are authenticated receipt observations; portable original object custody remains pending."]};
}
return reviewSavedNative(I,H);
