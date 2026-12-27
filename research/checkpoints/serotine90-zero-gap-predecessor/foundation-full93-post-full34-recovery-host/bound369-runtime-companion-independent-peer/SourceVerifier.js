function verifyFull93Bound369CompanionSource(input,U){
"use strict";
const checks=[],memo=new Map();
const canon=v=>Array.isArray(v)?"["+v.map(canon).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}":JSON.stringify(v);
const check=(name,pass,evidence)=>checks.push({name,pass:pass===true,evidence:evidence===undefined?null:evidence});
const eq=(name,a,b)=>check(name,canon(a)===canon(b));
const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
function id(s){if(!memo.has(s))memo.set(s,U.rawIdentity(U.utf8Encode(s,33554432)));return memo.get(s);}
function raw(name,w){eq(name+" whole bytes",id(w.body),pin(w.record));return w.body;}
function obj(name,w){return JSON.parse(raw(name,w));}
function has(name,s,parts){parts.forEach((p,n)=>check(name+" "+n,s.includes(p),p));}
function ordered(name,s,parts){let off=-1,okay=true;for(const p of parts){off=s.indexOf(p,off+1);if(off<0){okay=false;break;}}check(name,okay);}
function method(s,name){const a=s.split("\n"),r=new RegExp("^( *)def "+name+"\\("),p=a.findIndex(x=>r.test(x));if(p<0)throw Error("Missing source method "+name);const n=a[p].match(r)[1].length;let end=a.length;for(let j=p+1;j<a.length;j++){const q=a[j].match(/^( *)(?:def|class) /);if(q&&q[1].length<=n){end=j;break;}}return a.slice(p,end).join("\n");}
function original(name,w){return U.parseLosslessJSON(raw(name,w)).value;}
function num(v){if(typeof v==="number"){if(!Number.isSafeInteger(v))throw Error("Unsafe numeric field");return v;}const t=v&&v[U.NUMBER_TAG];if(typeof t!=="string"||!/^-?(0|[1-9][0-9]*)$/.test(t)||!Number.isSafeInteger(Number(t)))throw Error("Non-integer original field");return Number(t);}
const baseline=input.baseline,selected=input.selected;
for(const [key,w]of Object.entries(baseline))raw("baseline "+key,w);
for(const [key,w]of Object.entries(selected))raw("selected "+key,w);
raw("literal utility",input.byte_utility);
eq("utility selection",input.byte_utility.record.computed_git_blob,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
const B=JSON.parse(baseline.spec.body),S=JSON.parse(selected.spec.body),H=selected.host.body,W=selected.workflow.body,X=selected.selector.body,A=JSON.parse(selected.inactive.body);
const CR=obj("prior core review",baseline.independent_review),CI=obj("prior core index",baseline.independent_index);
const SR=obj("prior selector110 review",input.companion_source_review),SI=obj("prior selector110 index",input.companion_source_index);
raw("prior selector correction inverse",input.companion_source_inverse);
eq("core831 existing pass",CR.executable_source_evidence.passed,831);eq("core831 existing failure count",CR.executable_source_evidence.failed,0);
eq("core831 selects exact baseline",pin(CR.selected.controller),pin(baseline.host.record));
eq("core831 index joins review",pin(CI.review),pin(baseline.independent_review.record));
eq("selector110 existing pass",SR.independent_source_check.passed,110);eq("selector110 existing failure count",SR.independent_source_check.failed,0);
eq("selector110 unchanged exact body",pin(SR.selector),pin(selected.selector.record));
eq("selector full correction authority",pin(SR.full_inverse),pin(input.companion_source_inverse.record));
const expected={host:"a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b",spec:"8e25d5a4f9c4ef74991996335810eb7d13d9ac1e",workflow:"0dc33a47d25198c36f0c14f1c2f7afcf935e3d8b",inactive:"58528e2b1a008740e442e599dafa96270b03a23f",selector:"4a9d240993ef0f8cf74e3f0fd02e961a1784b509"};
for(const [k,v]of Object.entries(expected))eq("final selected "+k,selected[k].record.computed_git_blob,v);
const V=obj("complete7-pair binding inverse",input.inverse);
eq("inverse exact pin",input.inverse.record.computed_git_blob,"6c2ddc45397441ceee5476b1c0a759c2c1958ca1");
eq("inverse declared counts",[V.pair_count,V.stage_count],[7,11]);
eq("inverse position unit",V.position_unit,"UTF16_CODE_UNITS_EXACT_SOURCE_STRINGS");
const root=S.workflow.packet_directory;
const names={"host-spec.json":"spec","foundation_full93_host.py":"host","workflow.inactive.yml":"workflow","run-activation.json":"inactive","runtime_companion.py":"selector","authority/parent-root-custody-review.json":"parent_root_custody","authority/parent-independent-custody-review.json":"parent_peer_custody"};
const seen=new Set();let stages=0;
for(const [i,p]of V.pairs.entries()){
 check("unique inverse path "+i,!seen.has(p.path));seen.add(p.path);
 const relative=p.path.slice(root.length+1),key=names[relative];
 check("exact selected inverse path "+i,p.path===root+"/"+relative&&typeof key==="string");
 eq("complete after identity "+i,id(p.after.body),pin(p.after.record));
 eq("complete after selected body "+i,p.after.body,selected[key].body);
 let s=p.before===null?"":p.before.body;
 if(p.before!==null){eq("complete before identity "+i,id(s),pin(p.before.record));eq("exact reviewed baseline body "+i,s,baseline[key].body);}
 else check("only three created files "+i,["selector","parent_root_custody","parent_peer_custody"].includes(key));
 for(const [j,e]of p.stages.entries()){stages++;check("bounded positioned edit "+i+"/"+j,Number.isSafeInteger(e.start)&&e.start>=0&&e.start<=s.length);eq("exact removed span "+i+"/"+j,s.slice(e.start,e.start+e.before.length),e.before);s=s.slice(0,e.start)+e.after+s.slice(e.start+e.before.length);}
 eq("complete forward inverse "+i,s,p.after.body);
 for(let j=p.stages.length-1;j>=0;j--){const e=p.stages[j];eq("exact reverse span "+i+"/"+j,s.slice(e.start,e.start+e.after.length),e.after);s=s.slice(0,e.start)+e.before+s.slice(e.start+e.after.length);}
 eq("complete reverse inverse "+i,s,p.before===null?"":p.before.body);
}
eq("all7 inverse pairs",seen.size,7);eq("all11 inverse stages",stages,11);
const hostPair=V.pairs.find(p=>p.path===root+"/foundation_full93_host.py");
eq("host only three reviewed spans",hostPair.stages.map(e=>[e.before,e.after]),[
 ['SPEC_GIT = "62f476f3fefef666dab8c168bcab9f91f7a7f66f"','SPEC_GIT = "8e25d5a4f9c4ef74991996335810eb7d13d9ac1e"'],
 ['len(spec["source_files"]) == 11 and len({x["path"] for x in spec["source_files"]}) == 11','len(spec["source_files"]) == 12 and len({x["path"] for x in spec["source_files"]}) == 12'],
 ['require(len(records) == 16,"Exact11 runtime sources + host/spec/workflow + two actual reviews required")','require(len(records) == 17,"Exact12 runtime sources + host/spec/workflow + two actual reviews required")']
]);
const allowed=new Set(["state","parent","source_files","output_raw_contract","runtime_companion"]);
for(const k of new Set([...Object.keys(B),...Object.keys(S)]))if(!allowed.has(k))eq("unchanged spec field "+k,S[k],B[k]);
eq("first11 source rows remain literal",S.source_files.slice(0,11),B.source_files);
eq("one added selector row",S.source_files.length,12);eq("added selector exact path",S.source_files[11].path,root+"/runtime_companion.py");eq("added selector exact bytes",pin(S.source_files[11]),pin(selected.selector.record));
const oldContract={...S.output_raw_contract,whole_primary_only:true,optional_companion:false};eq("only two packaging flags changed",oldContract,B.output_raw_contract);
eq("primary-only flag now optional",S.output_raw_contract.whole_primary_only,false);eq("optional packaging flag",S.output_raw_contract.optional_companion,true);
eq("native component remains exact",S.component,B.component);eq("strict native caps literal",S.native_limits,B.native_limits);eq("group1200 no new debit",S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200});eq("prior0",S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0});
eq("native scope no expansion",S.counts,B.counts);eq("fixed target controller",S.component.controller.computed_git_blob,"a02502cb75274abeedab9f8bde82592fed8675a0");eq("fixed target scope",S.component.scope.computed_git_blob,"7e1852c933a6c9db6e76d712cbcadd9e88443432");
const changedParent=new Set(["source_commit","base_commit","run_id","job_id","attempt","artifact","artifact_name","binding_record","regular_files","payload_files","root_custody_review_record","independent_custody_review_record","outcome","native_attempt_record","native_acceptance_record","provider_archive_request_owner"]);
eq("parent keyset unchanged",Object.keys(S.parent).sort(),Object.keys(B.parent).sort());for(const k of Object.keys(B.parent))if(!changedParent.has(k))eq("unchanged parent qualification "+k,S.parent[k],B.parent[k]);
eq("bound parent state",S.state,"ROOT_BOUND_ONE_SUCCESSFUL_FULL34_RECOVERY_PRIMARY_FOR_FOUNDATION_FULL93");
const GP=input.genuine_parent,p=S.parent;
const wrappers=["root_admission","terminal_jobs","terminal_run","artifacts","host_review","independent_review","native_acceptance","native_attempt","original_log","producer_source"];
for(const k of wrappers)raw("genuine parent "+k,GP[k]);
const RA=JSON.parse(GP.root_admission.body),RJ=original("original terminal jobs",GP.terminal_jobs),RR=original("original terminal run",GP.terminal_run),AR=original("original artifact metadata",GP.artifacts),HR=JSON.parse(GP.host_review.body),PR=JSON.parse(GP.independent_review.body),NA=original("original native acceptance",GP.native_acceptance),NT=original("original native attempt",GP.native_attempt);
eq("genuine fixed369 execution",GP.execution,{source_commit:"e2a2bbb381ba150ca64b441eefa8aed5cd1a9325",base_commit:"7108c48411bb182af0dddae3d57d19fef5440136",run_id:52107789627,job_id:161123498714,attempt:1,terminal_outcome:"SUCCESS"});
for(const k of ["source_commit","base_commit","run_id","job_id","attempt"]){
 eq("parent execution "+k,p[k],GP.execution[k]);eq("Root original execution "+k,RA.execution[k],p[k]);eq("Root custody execution "+k,HR.execution[k],p[k]);eq("peer custody execution "+k,PR.execution[k],p[k]);
 eq("native acceptance execution "+k,["run_id","job_id","attempt"].includes(k)?num(NA[k]):NA[k],p[k]);eq("native attempt execution "+k,["run_id","job_id","attempt"].includes(k)?num(NT[k]):NT[k],p[k]);
}
eq("terminal run ID",num(RR.id),p.run_id);eq("terminal run source",RR.head_sha,p.source_commit);eq("terminal run attempt",num(RR.run_attempt),1);eq("terminal run status",RR.status,"completed");eq("terminal run conclusion",RR.conclusion,"success");
eq("one terminal job",num(RJ.total_count),1);const job=RJ.jobs[0];eq("actual job identity",num(job.id),p.job_id);eq("job run",num(job.run_id),p.run_id);eq("job source",job.head_sha,p.source_commit);eq("job conclusion",job.conclusion,"success");
const executionStep=job.steps.filter(x=>x.name==="Authenticate one failed366 primary and execute only full34");eq("one genuine execution step",executionStep.length,1);eq("actual execution step success",executionStep[0].conclusion,"success");
eq("one original artifact",num(AR.total_count),1);const artifact=AR.artifacts[0];eq("artifact exact ID",num(artifact.id),p.artifact.id);eq("artifact whole size",num(artifact.size_in_bytes),p.artifact.bytes);eq("artifact whole digest",artifact.digest,"sha256:"+p.artifact.sha256);eq("artifact actual name",artifact.name,p.artifact_name);eq("artifact source",artifact.workflow_run.head_sha,p.source_commit);eq("artifact run",num(artifact.workflow_run.id),p.run_id);eq("artifact unexpired when observed",artifact.expired,false);
eq("artifact fits existing finite bound",p.artifact.bytes<=S.limits.parent_max_archive_bytes,true);
eq("bound Root custody original",selected.parent_root_custody.body,GP.host_review.body);eq("bound peer custody original",selected.parent_peer_custody.body,GP.independent_review.body);
eq("Root custody byte pin",pin(p.root_custody_review_record),pin(selected.parent_root_custody.record));eq("peer custody byte pin",pin(p.independent_custody_review_record),pin(selected.parent_peer_custody.record));
eq("Root current admission present",RA.root_admission,true);eq("Root native admission present",RA.native_acceptance,true);eq("root joins independent review",pin(RA.independent_review),pin(GP.independent_review.record));
eq("previous native result remains separate",p.native_admission_record,null);
eq("whole archive not yet acquired",GP.output_archive_requests,0);eq("whole archive unheld",GP.output_archive_body_held,false);eq("prior original log closed",GP.original_log_closed,true);eq("prior log requests retained",GP.original_log_acquisition_count,1);
eq("whole LOG identity joins Root",pin(RA.original_log),pin(GP.original_log.record));
for(const [key,m]of Object.entries(HR.original_markers)){eq("marker whole bytes "+key,id(m.raw),pin(m.record));check("marker present in complete original log "+key,GP.original_log.body.includes(m.raw));eq("marker exact parsed value "+key,JSON.parse(m.raw),m.value);}
const custody=HR.original_markers.custody.value;
eq("genuine current complete custody",custody.status,"COMPLETE_OUTPUT_INVENTORY");eq("genuine copied2400",custody.files,2400);eq("bound payload count",p.payload_files,custody.files);eq("one self binding",p.regular_files,p.payload_files+1);
eq("actual binding byte identity",pin(p.binding_record),pin(custody.binding_record));eq("Root final binding joins",pin(p.binding_record),pin(RA.primary_binding_record));
eq("no custody errors",custody.custody_errors,0);eq("no unverified originals",custody.unverified_files,0);eq("no fallback",custody.fallback_upload_paths,[]);eq("whole366 authenticated",custody.whole_current366_verified,true);eq("exact compact retained",custody.retained_compact320_verified,true);
eq("genuine request counts",custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1});
eq("previous optional companion omitted",HR.original_markers.companion.value.status,"OMITTED_NO_PARTIAL_COMPANION_SELECTION");eq("no prior companion invented",PR.output_custody.optional_companion.artifact,null);
eq("original attempt pointer",pin(p.native_attempt_record),pin(GP.native_attempt.record));eq("original acceptance pointer",pin(p.native_acceptance_record),pin(GP.native_acceptance.record));
eq("native previous acceptance status",NA.status,S.producer.success_status);eq("native previous attempt status",NT.status,S.producer.success_status);eq("native previous failure absent",NT.failure,null);eq("native previous accepted2",Object.keys(NT.accepted_fresh_modules).length,2);
eq("previous full34 original scope",[num(NA.fresh_module_count),num(NA.fresh_full_endpoint_count),num(NA.fresh_explicit_arguments),num(NA.final_context_objects),num(NA.final_context_files)],[2,2,34,29,72]);
eq("expected old host outcome",p.outcome,{terminal_conclusion:"success",host_status:S.producer.success_status,native_attempt_status:S.producer.success_status,component_started:true,component_closed:true});
eq("literal old producer source",GP.producer_source.record.computed_git_blob,S.producer.host.computed_git_blob);
has("old host success assignment",method(GP.producer_source.body,"execute_component"),["self.component_started = True","gate.run()","gate.close_receipt(failure)","self.component_closed = True","require(failure is None and not gate.export_errors","self.status = gate.status"]);
has("old host result remains original future read",method(H,"authenticate_parent"),['result,_=original("receipts/host-result.json")','result["status"] == outcome["host_status"]','result["component_started"] == outcome["component_started"]','result["component_closed"] == outcome["component_closed"]']);
check("no synthesized old host-result wrapper",!Object.hasOwn(GP,"host_result"));
const pre=method(H,"source_preflight");has("exact source closure before intake",pre,["require_bound(spec)","for row in spec[\"source_files\"]:",'for which in ("root_custody_review","independent_custody_review"):',"Authority/source roles overlap",'require(len(records) == 17,','"selected clean-base source "+path']);
check("unique17 preflight source paths",new Set([...S.source_files.map(x=>x.path),S.workflow.controller_path,S.workflow.spec_path,S.workflow.inactive_path,p.root_custody_review_file,p.independent_custody_review_file]).size===17);
eq("root authority intended local path",p.root_custody_review_file,root+"/authority/parent-root-custody-review.json");eq("peer authority intended local path",p.independent_custody_review_file,root+"/authority/parent-independent-custody-review.json");
eq("workflow is old body two pin replacements plus exact suffix",W,baseline.workflow.body.replace(baseline.host.record.computed_git_blob,selected.host.record.computed_git_blob).replace(baseline.spec.record.computed_git_blob,selected.spec.record.computed_git_blob)+input.optional_workflow_suffix);
ordered("native preservation and primary before optional",W,["id: native","id: collect","id: primary","id: runtime_compact","name: Upload complete runtime-only companion"]);
eq("only two optional failure-isolated steps",(input.optional_workflow_suffix.match(/continue-on-error: true/g)||[]).length,2);
has("selection condition and primary outputs",input.optional_workflow_suffix,["always() && steps.primary.outcome == 'success' && steps.collect.outcome == 'success'","PRIMARY_UPLOAD_OUTCOME: \${{ steps.primary.outcome }}","PRIMARY_ARTIFACT_ID: \${{ steps.primary.outputs.artifact-id }}","PRIMARY_ARTIFACT_DIGEST: \${{ steps.primary.outputs.artifact-digest }}","timeout-minutes: 4","timeout --signal=TERM --kill-after=3s 180s python","ulimit -v 8388608",selected.selector.record.computed_git_blob]);
has("upload conditional and short three paths",input.optional_workflow_suffix,["steps.runtime_compact.outcome == 'success' && steps.runtime_compact.outputs.selected == 'true'","timeout-minutes: 5","foundation-full93-runtime-\${{ github.run_id }}-\${{ github.run_attempt }}","\${{ steps.runtime_compact.outputs.directory }}/retained/compact320.zip","\${{ steps.runtime_compact.outputs.directory }}/primary-artifact-bindings.original.json","\${{ steps.runtime_compact.outputs.directory }}/selection.json","include-hidden-files: true","compression-level: 0","if-no-files-found: error"]);
eq("three bounded upload paths",(input.optional_workflow_suffix.match(/^            \$\{\{ steps\.runtime_compact\.outputs\.directory \}\}\//gm)||[]).length,3);
const policy=S.runtime_companion;eq("exact selected selector policy",pin(policy.selected_source),pin(selected.selector.record));eq("policy selector path",policy.selected_source.path,S.source_files[11].path);eq("policy prior110 review",pin(policy.independent_selector_review),pin(input.companion_source_review.record));
for(const k of ["enabled","post_primary_upload_only","requires_complete_collector","native_scope_unchanged"])eq("policy true "+k,policy[k],true);
for(const k of ["selection_required_for_native_success","original_primary_bytes_changed"])eq("policy false "+k,policy[k],false);
for(const k of ["provider_requests","native_processes","new_mathematical_credit"])eq("policy zero "+k,policy[k],0);
eq("three files at1GiB180seconds",[policy.complete_regular_files,policy.complete_byte_cap,policy.selector_wall_seconds,policy.selector_external_timeout_seconds,policy.selector_external_cleanup_seconds],[3,1073741824,180,180,3]);
eq("compact immutable policy",policy.compact_record,SR.exact_payload.compact_record);eq("exact compact location",policy.compact_member,SR.exact_payload.compact_member);
eq("manifest member",policy.manifest_member,"selection.json");eq("original binding member",policy.binding_member,SR.exact_payload.original_primary_binding_member);eq("owned output directory",policy.directory,SR.exact_payload.directory_output);
has("selector matches unchanged full93 collector",X,['PRIMARY_DIRECTORY = "'+S.paths.output_directory+'"','b["schema"] == "p196-foundation-full93-post-full34-recovery-complete-custody-v1"','b["status"] == "COMPLETE_OUTPUT_INVENTORY"','b["whole_current_full34_verified"] is True','b["retained_compact320_verified"] is True','b["native_acceptance_claimed_by_collector"] is False']);
has("collector schema and exact original fields",method(H,"collect"),['"schema":"p196-foundation-full93-post-full34-recovery-complete-custody-v1"','"whole_current_full34_verified"','"retained_compact320_member"','"retained_compact320_record"','"native_acceptance_claimed_by_collector":False','"optional_companion_selected":False']);
eq("primary binding stays pre-companion",policy.original_primary_bytes_changed,false);
const expectedInactive={...JSON.parse(baseline.inactive.body),workflow_git_blob:selected.workflow.record.computed_git_blob,spec_git_blob:selected.spec.record.computed_git_blob,controller_git_blob:selected.host.record.computed_git_blob,parent_artifact_id:p.artifact.id};
eq("inactive only necessary pin propagation",A,expectedInactive);eq("current activation stays inactive",A.state,"INACTIVE_SOURCE_ONLY");for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])eq("future activationNULL "+k,A[k],null);
for(const [k,v]of Object.entries(S.future))eq("future executionNULL "+k,v,null);
for(const k of ["current_artifact","current_manifest_record","current_selection"])eq("future optional outputNULL "+k,policy[k],null);
for(const k of ["current_execution","current_originals","current_native_admission"])eq("input currentNULL "+k,input[k],null);
eq("old native result not installed",S.counts.new_parent_objects_installed,0);eq("no accepted native repeats",S.counts.accepted_native_reruns,0);eq("one current archive",S.counts.whole_current_archives_retained,1);
for(const k of ["provider_requests","native_processes","original_archive_requests"])eq("inverse zero operations "+k,V[k],0);
const failed=checks.filter(c=>!c.pass);
return{schema:"p196-full93-bound369-and-optional-companion-independent-source-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_BOUND369_SOURCE_AND_OPTIONAL_COMPANION_DELTA",passed:checks.length-failed.length,failed:failed.length,checks,selected:expected,inverse:{pairs:7,stages:11},prior_core831_reruns:0,prior_selector110_reruns:0,old_author_gates_rerun:0,current_actual_or_fixture_invocations:0,provider_archive_log_requests:0,native_processes:0,ref_or_activation_changes:0,current_execution:null,current_native_admission:null,parent_binding_qualification:"Genuine369 custody and native outcomes are referenced without repeating actual admission; missing original host-result is not synthesized and remains mandatory at live future intake."};
}
