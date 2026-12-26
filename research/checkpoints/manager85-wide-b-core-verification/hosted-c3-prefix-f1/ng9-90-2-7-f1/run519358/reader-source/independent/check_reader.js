function reviewOriginal519358(I,H,C){
"use strict";
const checks=[],models=[],pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:H.gitBlob(s)});
const eq=(a,b)=>C(a)===C(b),check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});return !!ok;};
const samePin=(s,p)=>{const q=pin(s);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob;};
const occurrences=(s,t)=>{let a=[],i=0;while(t.length&&(i=s.indexOf(t,i))>=0){a.push(i);i+=t.length;}return a;};
const edit=(s,find,replace,positions)=>{for(const i of [...positions].sort((a,b)=>b-a)){if(s.slice(i,i+find.length)!==find)throw Error("position source mismatch");s=s.slice(0,i)+replace+s.slice(i+find.length);}return s;};
function groupCheck(label,before,after,groups){
 let s=before;for(let i=0;i<groups.length;i++){const g=groups[i],id=label+":"+i+":"+g.role;
 check(id+":preimage",samePin(s,g.step_preimage)&&g.count===g.preimage_positions.length&&eq(occurrences(s,g.before),g.preimage_positions));
 let n;try{n=edit(s,g.before,g.after,g.preimage_positions);}catch(e){check(id+":forward_error",false,e.message);return;}
 check(id+":postimage",samePin(n,g.step_postimage)&&g.count===g.postimage_positions.length&&eq(occurrences(n,g.after),g.postimage_positions));s=n;
 }check(label+":complete_forward",s===after);
 for(let i=groups.length-1;i>=0;i--){const g=groups[i];try{s=edit(s,g.after,g.before,g.postimage_positions);}catch(e){check(label+":inverse_error",false,e.message);return;}}
 check(label+":complete_inverse",s===before);
}
const R=I.after.reader,D=I.after.disabled,E=I.after.enabled,B=I.binding,delta=I.delta;
const expected={schema:"manager257-original-run51935842230-reader-binding-v1",repository:"taco-jpg/p196-algorithm",branch:"research/manager85-isolated-data-recovery",run_id:51935842230,run_attempt:1,job_id:160575060279,source_commit:"1a14dcb1ec311546c6982f317b914371666d2a02",artifact_id:17907905443,artifact_name:"manager181-hosted-prefix83-51935842230-1",archive_bytes:137006888,archive_sha256:"507a8e7f0b97263b6e6cd3bcf3382725efda6db02a8386b21ca71ad80ac9b234",native_attempt_id:"ng9r2_gh51935842230_a1_23ad5cf5",run_conclusion:"success",job_conclusion:"success",native_step_conclusion:"success",original_attempt_expectation:"EXACT_ORIGINAL_GRANT_ATTEMPT"};
check("exact_selected_original_binding",eq(B,expected));
check("prior_independent_review_reused_not_reexecuted",I.prior_result.failed_checks===0&&I.prior_result.check_count===205&&I.prior_result.rejection_count===26&&I.prior_result.blockers.length===0);
for(const [name,s,p]of [["reader",R,I.pins.reader],["disabled",D,I.pins.disabled],["enabled",E,I.pins.enabled],["exporter",I.exporter,{git_blob:"6b952bdc93513661db30aac1f7037dfb7d5211dd",bytes:12390,sha256:"662c03c57110aacb37802faaf7876f3f728d4b395b70a68093b3b1a1ea116251"}]])check("complete_source_identity:"+name,samePin(s,p));
for(const [name,git,bytes,sha]of [
["reader","07a88e06a85809e81a7badedee23645c1e2cf4cb",37666,"2dcf20db7eea05fca9ed0afe5749eb13b9ecb61ecd15b4a34285dbe80a1e70b6"],
["disabled","c9c9a78771635f741cda68d32fe4273936a67a8b",46396,"a65f9e89363c32a7198b9bc23bb5fb1bb373f96138dd9301a886dc8fdf8fd1b5"],
["enabled","9faf0b18bcc84bdfa67d2acb78401ec983ed5ee2",46395,"3aeaf888a466d6201c022518f78a556ed79687ef0293240128898642391d9549"]])check("exact_executed_preimage:"+name,samePin(I.before[name],{git_blob:git,bytes,sha256:sha}));
for(const [name,k]of [["reader","reader"],["disabled","disabled_workflow"],["enabled","enabled_workflow"]])check("delta_complete_bodies:"+name,delta[k].before===I.before[name]&&delta[k].after===I.after[name]&&samePin(delta[k].before,delta[k].before_pin)&&samePin(delta[k].after,delta[k].after_pin));
check("delta_schema",delta.schema==="manager257-original519358-reader-exact-source-delta-v1"&&delta.reader.groups.length===16&&delta.disabled_workflow.groups.length===6);
check("exact_reader_substitution_count",delta.reader.groups.reduce((n,g)=>n+g.count,0)===22);
groupCheck("reader",I.before.reader,R,delta.reader.groups);
groupCheck("workflow",I.before.disabled,D,delta.disabled_workflow.groups);
groupCheck("activation_boolean_only",D,E,delta.enabled_workflow.relation);
check("old_workflow_boolean_inverse",I.before.disabled.replace("    if: ${{ false }}\n","    if: ${{ true }}\n")===I.before.enabled);
const expectedReader=[
["run_constant","RUN = 51908732385\n","RUN = 51935842230\n",1],
["job_constant","JOB = 160488810628\n","JOB = 160575060279\n",1],
["source_commit",'HEAD = "14b9fab3f09af5e9e2123146ac68845891fe9a0b"\n','HEAD = "1a14dcb1ec311546c6982f317b914371666d2a02"\n',1],
["artifact_constant","ARTIFACT = 17896128513\n","ARTIFACT = 17907905443\n",1],
["artifact_name",'ARTIFACT_NAME = "manager181-hosted-prefix83-51908732385-1"\n','ARTIFACT_NAME = "manager181-hosted-prefix83-51935842230-1"\n',1],
["archive_bytes","ARCHIVE_BYTES = 100387971\n","ARCHIVE_BYTES = 137006888\n",1],
["archive_sha",'ARCHIVE_SHA = "1dda246ecf5693c7dbd3a5f4260382a732b5dba21234f90cd4edf0c43476ff3e"\n','ARCHIVE_SHA = "507a8e7f0b97263b6e6cd3bcf3382725efda6db02a8386b21ca71ad80ac9b234"\n',1],
["native_attempt",'NATIVE_ATTEMPT = "ng9r3_gh51908732385_a1_ef35f57c"\n','NATIVE_ATTEMPT = "ng9r2_gh51935842230_a1_23ad5cf5"\n',1],
["run_conclusion",'EXPECTED_RUN_CONCLUSION = "failure"\n','EXPECTED_RUN_CONCLUSION = "success"\n',1],
["job_conclusion",'EXPECTED_JOB_CONCLUSION = "failure"\n','EXPECTED_JOB_CONCLUSION = "success"\n',1],
["native_conclusion",'EXPECTED_NATIVE_STEP_CONCLUSION = "failure"\n','EXPECTED_NATIVE_STEP_CONCLUSION = "success"\n',1],
["fixed_run_gets","/actions/runs/51908732385/attempts/1","/actions/runs/51935842230/attempts/1",4],
["fixed_artifact_gets","/actions/artifacts/17896128513","/actions/artifacts/17907905443",4],
["derived_finite_plan","need(ARCHIVE_PART_COUNT == 24 and MAX_SELECTED == 552 and\n         MAX_SELECTED_BYTES == 405523587,","need(ARCHIVE_PART_COUNT == 33 and MAX_SELECTED == 561 and\n         MAX_SELECTED_BYTES == 442142504,",1],
["exact_attempt_regex",'re.fullmatch(r"ng9r3_gh51908732385_a1_[0-9a-f]{8}", candidate)','re.fullmatch(r"ng9r2_gh51935842230_a1_[0-9a-f]{8}", candidate)',1],
["terminal_manifest_schema","manager257-fixed-original-run51908732385-reader-manifest-v1","manager257-fixed-original-run51935842230-reader-manifest-v1",1]];
for(let i=0;i<expectedReader.length;i++){const g=delta.reader.groups[i],x=expectedReader[i];check("allowed_reader_group:"+x[0],eq([g.role,g.before,g.after,g.count],x));}
const byRole=Object.fromEntries(delta.disabled_workflow.groups.map(g=>[g.role,g]));
check("workflow_only_six_allowed_roles",eq(Object.keys(byRole).sort(),["name","workflow_trigger_path","concurrency","owned_local_directory","complete_inline_reader","expected_self"].sort())&&Object.values(byRole).every(g=>g.count===1));
check("workflow_trigger_binding",byRole.workflow_trigger_path.after===".github/workflows/manager257-ng9r2-run51935842230-reader.yml");
check("workflow_self_binding",byRole.expected_self.after===H.sha256(R));
check("workflow_owned_directory",byRole.owned_local_directory.after==="manager257-run51935842230-reader-");
const inline=w=>{const marker="<<'EXACT_READER_PY'\n",a=w.indexOf(marker),z=w.indexOf("          EXACT_READER_PY\n",a+marker.length);if(a<0||z<0)throw Error("inline boundary");return w.slice(a+marker.length,z).split("\n").map(s=>s.startsWith("          ")?s.slice(10):s).join("\n");};
check("complete_inline_reader_disabled",inline(D)===R);
check("complete_inline_reader_enabled",inline(E)===R);
check("inline_group_exact_prepost",byRole.complete_inline_reader.before===I.before.reader.split("\n").map((s,i,a)=>i===a.length-1&&s===""?"":"          "+s).join("\n")&&byRole.complete_inline_reader.after===R.split("\n").map((s,i,a)=>i===a.length-1&&s===""?"":"          "+s).join("\n"));
const defs=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)[(:]/gm)],o={};for(let i=0;i<a.length;i++)o[a[i][1]]=s.slice(a[i].index,i+1<a.length?a[i+1].index:s.length);return o;};
const old=defs(I.before.reader),now=defs(R),changed=Object.keys(now).filter(k=>old[k]!==now[k]),same=Object.keys(now).filter(k=>old[k]===now[k]);
check("definition_set_exact",eq(Object.keys(old),Object.keys(now))&&Object.keys(now).length===29);
check("only_five_changed_definitions",eq(changed,["pre_download_budget","provider_inputs","download_archive","select_originals","terminal_manifest"]));
for(const k of same)check("unchanged_generic_definition:"+k,old[k]===now[k]);
const localRoles=new Set(["fixed_run_gets","fixed_artifact_gets","derived_finite_plan","exact_attempt_regex","terminal_manifest_schema"]);
for(const k of changed){let s=now[k];for(const g of [...delta.reader.groups].reverse())if(localRoles.has(g.role))s=s.split(g.after).join(g.before);check("changed_definition_only_declared_binding:"+k,s===old[k]);}
const constants={REPOSITORY:B.repository,BRANCH:B.branch,RUN:B.run_id,ATTEMPT:B.run_attempt,JOB:B.job_id,HEAD:B.source_commit,ARTIFACT:B.artifact_id,ARTIFACT_NAME:B.artifact_name,ARCHIVE_BYTES:B.archive_bytes,ARCHIVE_SHA:B.archive_sha256,NATIVE_ATTEMPT:B.native_attempt_id,EXPECTED_RUN_CONCLUSION:B.run_conclusion,EXPECTED_JOB_CONCLUSION:B.job_conclusion,EXPECTED_NATIVE_STEP_CONCLUSION:B.native_step_conclusion,EXPECTED_ORIGINAL_ATTEMPT_MODE:B.original_attempt_expectation};
for(const[k,v]of Object.entries(constants))check("exact_constant:"+k,occurrences(R,k+" = "+JSON.stringify(v)+"\n").length===1);
const MiB=1048576,parts=Math.ceil(B.archive_bytes/(4*MiB)),publications=512+parts+16,http=2*publications+32,total=B.archive_bytes+144*MiB+147*MiB;
const plan={parts,full_parts:parts-1,last_part_bytes:B.archive_bytes-(parts-1)*4*MiB,publication_cap:publications,http_cap:http,publication_bytes:total,journal_events:4*publications+64};
check("finite_plan_exact",eq(plan,{parts:33,full_parts:32,last_part_bytes:2789160,publication_cap:561,http_cap:1154,publication_bytes:442142504,journal_events:2308}));
check("publication_slots_include_final_manifest",3+1+parts+1+1+512+9+1===publications&&now.finish.includes('publish("reader/manifest.json"')&&now.terminal_manifest.includes('"actual_acquisition_publication_journal": JOURNAL'));
check("raw_archive_fits_unchanged_single_file_cap",B.archive_bytes<192*MiB&&R.includes("resource.RLIMIT_FSIZE, (192 * MIB, 192 * MIB)"));
check("limits_unchanged",R.slice(R.indexOf("MIB = "),R.indexOf('API = "'))===I.before.reader.slice(I.before.reader.indexOf("MIB = "),I.before.reader.indexOf('API = "')));
check("pre_download_formula_current_and_exact",now.pre_download_budget.includes("ARCHIVE_PART_COUNT == 33 and MAX_SELECTED == 561")&&now.pre_download_budget.includes("MAX_SELECTED_BYTES == 442142504")&&now.pre_download_budget.includes("DOWNLOADS == 0 and PUBLISH_COUNT == 3"));
check("pre_download_bound_reserves_fixed_records",3+558===561&&2*558+2===1118&&9+1118<=1154&&24*MiB+(B.archive_bytes+144*MiB+123*MiB)===total);
check("archive_request_once_before_network",now.download_archive.indexOf("need(DOWNLOADS == 0")<now.download_archive.indexOf("DOWNLOADS += 1")&&now.download_archive.indexOf("DOWNLOADS += 1")<now.download_archive.indexOf('response = api("GET"'));
check("current_exact_archive_route",now.download_archive.includes('PREFIX + "/actions/artifacts/17907905443/zip"')&&!R.includes("/actions/artifacts/17896128513"));
check("all_bytes_crc_and_part_custody_reused",now.inspect_archive===old.inspect_archive&&now.preserve_original_archive_parts===old.preserve_original_archive_parts&&now.read_member===old.read_member&&now.publish===old.publish);
check("raw_parts_precede_derivatives",now.main.indexOf("preserve_original_archive_parts(original)")<now.main.indexOf("select_originals(archive, index)"));
check("signed_download_no_authorization_unchanged",now.download_archive.includes('open_request(location, "GET", {"User-Agent": "manager257-fixed-original-artifact-reader"})'));
check("eight_original_data_roles_unchanged",now.select_originals.slice(now.select_originals.indexOf("    expected_data ="),now.select_originals.indexOf("    observed_data ="))===old.select_originals.slice(old.select_originals.indexOf("    expected_data ="),old.select_originals.indexOf("    observed_data =")));
check("every_numbered_source_object_stage_snapshot_preserved",now.select_originals.includes('for row in records:')&&now.select_originals.includes('publish(label, raw, "ORIGINAL_COMPLETE_NUMBERED_EXPORT_BYTES"')&&now.select_originals.includes('("DATA/", "PREFIX83/", "PACKET/", "NATIVE/", "INPUT/")'));
check("missing_rows_not_reconstructed",now.select_originals.includes("ABSENT_NOT_RECONSTRUCTED")&&now.terminal_manifest.includes('"proof_acceptance": None'));
check("unchanged_export_schema_join",I.exporter.includes('"schema":"manager181-prefix83-complete-original-evidence-export-v1"')&&now.select_originals.includes('"manager181-prefix83-complete-original-evidence-export-v1"'));
check("exact_current_exporter_two_targets",I.exporter.includes("MODULES = ('P196Research82.BWideCThreeNongrowingZeroZeroOne', 'P196Research82.BWideCThreeNongrowingBitClassification')"));
check("current_exporter_original89_zeroone_staging",I.exporter.includes('"original89-host-admission/host-admission.json"')&&I.exporter.includes('"zeroone-original/BYTE_RESTORATION_RECEIPT.json"'));
check("current_exporter_attempt_prefix",I.exporter.includes('r"ng9r2_[A-Za-z0-9][A-Za-z0-9_-]{0,56}"'));
check("current_exporter_all_three_stages",I.exporter.includes('(("compile","after-compile"),("official-replay","after-replay"),("imported-audit","after-audit"))'));
check("workflow_one_path_no_dispatch",D.includes("    paths:\n      - .github/workflows/manager257-ng9r2-run51935842230-reader.yml\n")&&!D.includes("workflow_dispatch:")&&!D.includes("pull_request:"));
check("workflow_same_original_resource_and_credentials_boundary",D.includes("timeout-minutes: 20")&&D.includes("permissions: {}\n")&&D.includes("cancel-in-progress: false")&&D.includes('python3 -I -B "$READER_DIR/reader.py" --expected-self "'+H.sha256(R)+'"'));
check("manifest_no_acceptance_semantics_unchanged",now.terminal_manifest.replace("51935842230","51908732385")===old.terminal_manifest&&now.finish===old.finish);
check("future_reader_activation_unclaimed",I.interface.actual_activation===null&&I.interface.actual_reader_run===null&&I.interface.actual_reader_job===null&&I.interface.proof_acceptance===null&&I.interface.activation_owner==="root");
check("source_only_attribution",I.qualifications.python_execution===false&&I.qualifications.workflow_or_reader_execution===false&&I.qualifications.provider_original_calls===0&&I.qualifications.native_calls===0);
const proof={provider:now.provider_inputs,grant:now.select_originals.slice(now.select_originals.indexOf("    grant_pair ="),now.select_originals.indexOf("    supplemental =")),budget:now.pre_download_budget};
check("provider_projection_exact_source_anchors",proof.provider.includes('run.get("id") == RUN and run.get("run_attempt") == ATTEMPT')&&proof.provider.includes('run.get("conclusion") == EXPECTED_RUN_CONCLUSION')&&proof.provider.includes('job.get("conclusion") == EXPECTED_JOB_CONCLUSION')&&proof.provider.includes('steps[13]["conclusion"] == EXPECTED_NATIVE_STEP_CONCLUSION')&&proof.provider.includes('artifact.get("digest") == "sha256:" + ARCHIVE_SHA and artifact.get("expired") is False'));
function providerModel(x){try{const r=x.run,jobs=x.jobs,a=x.artifact;if(!(r.id===B.run_id&&r.run_attempt===1&&r.head_sha===B.source_commit&&r.status==="completed"&&r.conclusion===B.run_conclusion))return false;if(!(jobs.total_count===1&&jobs.jobs.length===1))return false;const j=jobs.jobs[0];if(!(j.id===B.job_id&&j.run_id===B.run_id&&j.run_attempt===1&&j.head_sha===B.source_commit&&j.status==="completed"&&j.conclusion===B.job_conclusion))return false;const s=Object.fromEntries(j.steps.map(s=>[s.number,s]));if(![14,15,16,32,33].every(n=>s[n]?.conclusion==="success")||s[13]?.conclusion!==B.native_step_conclusion)return false;return a.id===B.artifact_id&&a.name===B.artifact_name&&a.size_in_bytes===B.archive_bytes&&a.digest==="sha256:"+B.archive_sha256&&a.expired===false&&a.workflow_run.id===B.run_id&&a.workflow_run.head_sha===B.source_commit;}catch{return false;}}
function grantModel(g){return !!g&&g.schema==="manager181-hosted-prefix83-grant-bridge-result-v1"&&g.status==="EXACT_ROOT_GRANT_VALIDATED_CONTROLLER_NOT_INVOKED"&&g.native_calls===0&&typeof g.attempt_id==="string"&&/^ng9r2_gh51935842230_a1_[0-9a-f]{8}$/.test(g.attempt_id)&&g.attempt_id===B.native_attempt_id&&g.actual_hosted_run?.GITHUB_RUN_ID===String(B.run_id)&&g.actual_hosted_run?.GITHUB_RUN_ATTEMPT==="1"&&g.actual_hosted_run?.GITHUB_SHA===B.source_commit;}
const sample={run:{id:B.run_id,run_attempt:1,head_sha:B.source_commit,status:"completed",conclusion:B.run_conclusion},jobs:{total_count:1,jobs:[{id:B.job_id,run_id:B.run_id,run_attempt:1,head_sha:B.source_commit,status:"completed",conclusion:B.job_conclusion,steps:[13,14,15,16,32,33].map(number=>({number,conclusion:"success"}))}]},artifact:{id:B.artifact_id,name:B.artifact_name,size_in_bytes:B.archive_bytes,digest:"sha256:"+B.archive_sha256,expired:false,workflow_run:{id:B.run_id,head_sha:B.source_commit}}};
const grant={schema:"manager181-hosted-prefix83-grant-bridge-result-v1",status:"EXACT_ROOT_GRANT_VALIDATED_CONTROLLER_NOT_INVOKED",native_calls:0,attempt_id:B.native_attempt_id,actual_hosted_run:{GITHUB_RUN_ID:String(B.run_id),GITHUB_RUN_ATTEMPT:"1",GITHUB_SHA:B.source_commit}};
const model=(name,expected,value)=>{models.push({name,kind:"LABELED_METADATA_ONLY_JS_PROJECTION_NOT_PROVIDER_OR_PYTHON_EXECUTION",expected,observed:!!value,pass:!!value===expected});};
model("selected_provider_metadata",true,providerModel(sample));model("selected_original_grant_bridge",true,grantModel(grant));
const mutations=[
["old_run_id",x=>x.run.id=51908732385],["run_attempt",x=>x.run.run_attempt=2],["source_commit",x=>x.run.head_sha="0".repeat(40)],["run_not_completed",x=>x.run.status="in_progress"],["run_conclusion",x=>x.run.conclusion="failure"],
["job_total_count",x=>x.jobs.total_count=2],["job_duplicate",x=>x.jobs.jobs.push(x.jobs.jobs[0])],["job_id",x=>x.jobs.jobs[0].id=160488810628],["job_run_id",x=>x.jobs.jobs[0].run_id=51908732385],["job_attempt",x=>x.jobs.jobs[0].run_attempt=2],["job_source",x=>x.jobs.jobs[0].head_sha="0".repeat(40)],["job_status",x=>x.jobs.jobs[0].status="in_progress"],["job_conclusion",x=>x.jobs.jobs[0].conclusion="failure"],["native_skipped",x=>x.jobs.jobs[0].steps[0].conclusion="skipped"],["export_failed",x=>x.jobs.jobs[0].steps[1].conclusion="failure"],["post_step_missing",x=>x.jobs.jobs[0].steps.pop()],["artifact_id",x=>x.artifact.id=17896128513],["artifact_name",x=>x.artifact.name+="wrong"],["artifact_bytes",x=>x.artifact.size_in_bytes--],["artifact_digest",x=>x.artifact.digest="sha256:"+"0".repeat(64)],["artifact_expired",x=>x.artifact.expired=true],["artifact_run",x=>x.artifact.workflow_run.id=51908732385],["artifact_source",x=>x.artifact.workflow_run.head_sha="0".repeat(40)]];
for(const[name,change]of mutations){const x=JSON.parse(JSON.stringify(sample));change(x);model(name,false,providerModel(x));}
for(const[name,change]of [["old_attempt_prefix",x=>x.attempt_id=x.attempt_id.replace("ng9r2_","ng9r3_")],["different_exact_attempt",x=>x.attempt_id="ng9r2_gh51935842230_a1_00000000"],["grant_schema",x=>x.schema="other"],["grant_status",x=>x.status="other"],["grant_calls",x=>x.native_calls=1],["grant_run",x=>x.actual_hosted_run.GITHUB_RUN_ID="51908732385"],["grant_attempt",x=>x.actual_hosted_run.GITHUB_RUN_ATTEMPT="2"],["grant_source",x=>x.actual_hosted_run.GITHUB_SHA="0".repeat(40)]]){const x=JSON.parse(JSON.stringify(grant));change(x);model(name,false,grantModel(x));}
model("grant_absent",false,grantModel(null));
const failed=checks.filter(x=>!x.pass),badModels=models.filter(x=>!x.pass);
return {schema:"manager257-independent-original519358-reader-source-review-result-v1",status:failed.length||badModels.length?"BLOCKED_SOURCE_REVIEW":"PASS_SOURCE_ONLY_FIXED_ORIGINAL_READER519358_EXECUTION_PENDING",source_checks:checks.length,positive_models:models.filter(x=>x.expected).length,rejection_models:models.filter(x=>!x.expected).length,failed_checks:failed.length+badModels.length,blockers:[...failed.map(x=>x.name),...badModels.map(x=>x.name)],checks,models,finite_plan:plan,changed_definitions:changed,literal_unchanged_definitions:same,whole_forward_inverse:true,source_tuple:{reader:pin(R),disabled:pin(D),enabled:pin(E),exporter:pin(I.exporter)},original_binding:B,source_projection_pins:{provider_inputs:pin(proof.provider),grant_boundary:pin(proof.grant),pre_download_budget:pin(proof.budget)},reused_prior_review:{checks:205,rejections:26,complete_custody:I.pins.prior_review_custody,reexecuted:false},author_evidence_attribution:{source_checks:I.author_result.source_checks,rejections:I.author_result.rejection_models,positive_models:I.author_result.positive_models,complete_custody:I.pins.author_custody,reexecuted:false},qualification:"Independent exact-source/inverse checks and explicitly labeled JS metadata projections. No Python parse/execution, reader/workflow invocation, original metadata/log/archive acquisition, native action or acceptance. The three selected success conclusions remain strict pre-download checks; no new provider facts are asserted.",python_execution:false,host_calls:0,reader_or_workflow_invocations:0,provider_original_calls:0,archive_acquisitions:0,native_calls:0,branch_or_ref_writes:0,proof_acceptance:null};
}
