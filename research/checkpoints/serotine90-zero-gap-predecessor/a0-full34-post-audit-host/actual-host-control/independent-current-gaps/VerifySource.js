/* Independent source/inverse review only. The selected actual verifier and decoder are never called. */
function reviewFull34PostAuditHostControlSource(P,U){
"use strict";
const checks=[],memo=new Map();
const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const hash=b=>{if(!memo.has(b))memo.set(b,U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes)));return memo.get(b);};
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
function ck(name,v){if(!v)throw Error("INDEPENDENT_FULL34_SOURCE: "+name);checks.push({name,status:"PASS"});}
function checked(x,label){ck(label+" complete text",x&&typeof x.body==="string");ck(label+" exact bytes",same(hash(x.body),pin(x.record)));return x.body;}
function has(label,body,parts){parts.forEach((x,i)=>ck(label+" "+i,body.includes(x)));}
const raw=checked(P.reviewed_source_input,"complete author source input"),I=JSON.parse(raw);
const index=JSON.parse(checked(P.reviewed_index,"selected author index"));
ck("exact selected source input",pin(P.reviewed_source_input.record).computed_git_blob==="0f878465782fa5ce42e3d9c22294975588a7d812");
ck("exact selected author index",pin(P.reviewed_index.record).computed_git_blob==="f832b318b7b66e03eca30cb8ac77ee671f041912");
ck("source-only review; current evidence absent",P.current_actual_evidence===null&&Object.values(P.operations).every(x=>x===0));
ck("source authorship disclosed",P.authorship.selected_author==="/root/strip_states_review"&&P.authorship.producer_author==="/root/zero_gap_review"&&P.authorship.reviewer==="/root/current_gaps"&&P.authorship.shared_infrastructure_and_full93_involvement===true);
for(const [key,obj]of Object.entries(I.selected))checked(obj,"selected "+key);
const V=I.selected.verifier.body,D=I.selected.decoder.body,T=JSON.parse(I.selected.template.body),DT=JSON.parse(I.selected.decoder_template.body),C=JSON.parse(I.selected.contract.body);
ck("exact selected verifier",pin(I.selected.verifier.record).computed_git_blob==="0a06e264d0c769b39c0d0b9c37f97188dece119e");
ck("exact selected decoder",pin(I.selected.decoder.record).computed_git_blob==="dfa37c1f0c4fc13cac9169367c7139ef6de29259");
ck("exact selected templates/contract",pin(I.selected.template.record).computed_git_blob==="ddce45abbaf45fc62300eab813e8312d13591a02"&&pin(I.selected.decoder_template.record).computed_git_blob==="afda19f7385f8ac659761cbf89640f18346c58c1"&&pin(I.selected.contract.record).computed_git_blob==="49776a442065865889d0196648d427232630cd7e");
Function(V);Function(D);
ck("JavaScript syntax compiled without executing selected bodies",true);
const inv=JSON.parse(checked(I.inverse,"full inverse"));
ck("full7/63/63 inverse",same(inv.counts,{pairs:7,literal_pairs:2,stages:63,positions:63})&&inv.pairs.length===7);
let stageCount=0;
for(const p of inv.pairs){
  let current=checked(p.before,p.name+" before");checked(p.after,p.name+" after");
  for(const [i,s]of p.stages.entries()){
    ck(p.name+" stage "+i+" before hash",same(hash(current),pin(s.before)));
    ck(p.name+" stage "+i+" exact span",Number.isInteger(s.position)&&s.position>=0&&current.slice(s.position,s.position+s.deleted.length)===s.deleted);
    current=current.slice(0,s.position)+s.inserted+current.slice(s.position+s.deleted.length);
    ck(p.name+" stage "+i+" after hash",same(hash(current),pin(s.after)));stageCount++;
  }
  ck(p.name+" complete forward body",current===p.after.body);
  for(const [i,s]of [...p.stages].reverse().entries()){
    ck(p.name+" reverse "+i+" exact span",current.slice(s.position,s.position+s.inserted.length)===s.inserted);
    current=current.slice(0,s.position)+s.deleted+current.slice(s.position+s.inserted.length);
  }
  ck(p.name+" complete inverse body",current===p.before.body);
}
ck("exact complete stage count",stageCount===63);
const pair=(name)=>inv.pairs.find(p=>p.name===name);
ck("selected verifier equals inverse endpoint",pair("host_actual_verifier").after.body===V);
ck("selected decoder equals inverse endpoint",pair("binding_decoder").after.body===D);
for(const [name,key]of [["actual_input_template","template"],["binding_decoder_template","decoder_template"],["host_output_contract","contract"]])
  ck("selected final "+name,pair(name).after.body===I.selected[key].body);
let reconstructed=pair("binding_decoder").before.body;
for(const tr of inv.decoder_semantic_transformations){
 ck("decoder bounded substitution "+tr.from,reconstructed.split(tr.from).length-1===tr.occurrences);
 reconstructed=reconstructed.split(tr.from).join(tr.to);
}
ck("decoder only six declared namespace/ID substitutions",inv.decoder_semantic_transformations.length===6&&reconstructed===D);
checked(I.native_actual.verifier,"unchanged native actual verifier");
checked(I.native_actual.output_contract,"unchanged native output contract");
ck("native1e786 literal",pin(I.native_actual.verifier.record).computed_git_blob==="1e7866cc90777211e2b192cf1bb18a13e2f89d92"&&pair("unchanged_native_full34_verifier").before.body===I.native_actual.verifier.body&&pair("unchanged_native_full34_verifier").after.body===I.native_actual.verifier.body);
ck("native output contract literal",pin(I.native_actual.output_contract.record).computed_git_blob==="e2784ed546d969684e9a03f9df41c20d7f0bc8cc"&&pair("unchanged_native_full34_output_contract").before.body===I.native_actual.output_contract.body&&pair("unchanged_native_full34_output_contract").after.body===I.native_actual.output_contract.body);
const files=I.producer.runtime_files;
ck("27 complete exact producer bodies",Object.keys(files).length===27&&I.producer.exact_complete27_runtime_bodies===true);
for(const [path,obj]of Object.entries(files)){checked(obj,"producer "+path);ck("safe producer path "+path,!path.startsWith("/")&&!path.split("/").some(p=>!p||p==="."||p===".."));}
const dir="research/checkpoints/serotine90-zero-gap-predecessor/a0-full34-post-audit-host";
const host=files[dir+"/a0_full34_host.py"],specBody=files[dir+"/host-spec.json"],workflow=files[dir+"/workflow.inactive.yml"],selector=files[dir+"/compact_companion.py"];
const H=host.body,S=JSON.parse(specBody.body),W=workflow.body,Q=selector.body;
ck("exact final producer7fbac",same(index.producer.host,pin(host.record))&&same(index.producer.spec,pin(specBody.record))&&same(index.producer.workflow,pin(workflow.record))&&same(index.producer.selector,pin(selector.record))&&index.producer_index.computed_git_blob==="7fbac788f7f13ca02f75227e0078a17d9fd93cad");
ck("held producer exact identity crosscheck",same(pin(host.record),P.expected_producer.host)&&same(pin(specBody.record),P.expected_producer.spec)&&same(pin(workflow.record),P.expected_producer.workflow)&&same(pin(selector.record),P.expected_producer.selector));
for(const k of ["host_source","host_spec","host_workflow","host_selector","component_scope","component_binding_template","parent_custody_review"])checked(T[k],"fixed template "+k);
ck("actual template embeds same producer",T.host_source.body===H&&T.host_spec.body===specBody.body&&T.host_workflow.body===W&&T.host_selector.body===Q);
ck("15 current inputs unbound",T.required_null_fields.length===15&&T.required_null_fields.every(k=>T[k]===null));
ck("decoder current input unbound",DT.log===null&&Object.values(DT.expected).every(v=>v===null));
ck("current packet actual fields null",I.current_execution===null&&I.current_original_log===null&&I.current_artifacts===null&&I.current_native_admission===null);
ck("no selected verifier/decoder/old suite invocation",Object.values(I.operations).every(x=>x===0)&&I.native_actual.invocations===0);
const ex=S.host_binding_export;
ck("exact producer binding namespace",ex.prefix==="FULL34_HOST_BINDING"&&ex.schema==="p196-full34-host-original-component-bindings-export-v1"&&ex.first_transfer_id===8600000000);
ck("exact two producer binding files",same(ex.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"])&&same(DT.members,ex.members)&&same(DT.transfer_ids,[8600000000,8600000001]));
ck("binding limits2/1MiB/2MiB/4MiB/12KiB/16KiB/20s",ex.maximum_files===2&&ex.per_file_bytes===1048576&&ex.total_original_bytes===2097152&&ex.console_bytes===4194304&&ex.chunk_raw_bytes===12288&&ex.chunk_base64_bytes===16384&&ex.wall_seconds===20);
ck("complete maximum binding frame count fits180",2*Math.ceil(ex.per_file_bytes/ex.chunk_raw_bytes)+5<=180);
has("decoder original LOG and execution gates",D,['U.assertIdentity(U.rawIdentity(logBytes),normalize(expected.log_record)','Number.isSafeInteger(expected.run_id)&&expected.run_id>0&&expected.attempt===1','replace(/^\\uFEFF/,"")','v.run_id===String(expected.run_id)&&v.attempt===String(expected.attempt)']);
has("decoder strict transfer protocol",D,['slot=v.transfer_id-8600000000','v.member===members[slot]','!transfers.has(v.transfer_id)','t.complete===null','v.index>=0&&v.index<t.begin.chunks','!t.chunks.has(v.index)','U.decodeCanonicalBase64(v.base64)','bytes.length===wanted','equal(header,t.begin)','t.chunks.size===t.begin.chunks','U.assertIdentity(record,normalize(t.begin.record)','U.equalBytes(U.utf8Encode(body),raw)','U.parseLosslessJSON(body)']);
has("decoder partial and required-complete distinction",D,['if(!t.complete){incomplete.push','if(expected.require_both===true)','files.length===2&&incomplete.length===0&&reports.length===1','report.native_raw_members_added===0','native31_files_added:0','native_acceptance:false,missing_bytes_synthesized:0']);
ck("zero field distinction matches producer report",H.includes('"native_raw_members_added": 0')&&!H.includes('"native31_files_added":')&&D.includes("report.native_raw_members_added===0")&&D.includes("native31_files_added:0")&&V.includes("bindings.native31_files_added===0")&&V.includes("report.native_raw_members_added===0"));
has("host original LOG and lossless records",V,['U.parseLosslessJSON(p.body).value','U.equalLosslessValues(a,b)','U.assertIdentity(logId,norm(I.original_log.record)','U.assertIdentity(norm(native.original_log),norm(I.original_log.record)','U.assertIdentity(norm(bindings.original_log),norm(I.original_log.record)']);
has("host terminal current-source identity",V,['jobs.total_count===1&&jobs.jobs.length===1','job.status==="completed"','e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")','job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit','job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name','activation.state==="ROOT_BOUND_ONE_AUDIT_PRIMARY_FOR_FULL34"','activation.parent_artifact_id===17971991313']);
has("exact source/clearance/activation",V,['activation.controller_git_blob===norm(I.host_source.record).computed_git_blob','activation.selector_git_blob===norm(I.host_selector.record).computed_git_blob','activation.root_host_review===norm(I.root_source_review.record).computed_git_blob','activation.fresh_carrier_clearance===norm(I.fresh_clearance.record).computed_git_blob','I.activation_delta.length===2','x.before.sha==="825afc94431b326644f0a36d407abdc0ad527e24"']);
has("current binding literal authority",V,['b.state==="ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"','b.supplier_mode==="RESTORE_ACCEPTED27_BUILD_FULL34"','same(b.parent,scope.admitted_parent','same(b.accepted_next18,spec.accepted_next18','same(b.compact_parent,scope.accepted_next18_requirement.bound_compact_parent','Object.keys(root).sort(),Object.keys(template).sort()','Object.keys(bound).sort(),Object.keys(root).sort()']);
has("exact three materialization substitutions",V,['["input_root","runtime_root","whole_current_carrier_custody"]','req(root[k]===null','same(bound[k],root[k],"Only three materialization substitutions "+k)','bound.input_root===I.runner_temp+"/"+scope.paths.input_directory','bound.runtime_root===I.runner_temp+"/"+scope.paths.runtime_directory','bound.whole_current_carrier_custody===root.whole_compact_carrier_custody']);
has("literal producer materialization",H,['binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),\n                           whole_current_carrier_custody=str(prepared.archive))','binding.update(state="ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"','job_name=self.spec["workflow"]["job_key"]','whole_next18_carrier_custody=str(self.out/self.spec["paths"]["derived_next18_archive"])']);
has("binding reports actual schema and string run",V,['bindings.reports.length===1','report.run_id===String(e.run_id)&&report.attempt===String(e.attempt)','same(report.caps,spec.host_binding_export','report.original_bytes_rewritten===0&&report.missing_originals_synthesized===0','report.missing_originals.length===0&&report.export_errors.length===0','report.raw_original_bytes_read===bindings.files.reduce','report.raw_frame_console_bytes<=4194304']);
const match=/const expectedNativeMembers=(\[[^\n;]*\]);/.exec(V);ck("literal prospective native member list",!!match);
const observedNames=JSON.parse(match[1]),expected=["full34-parent27-validation.json","full34-acceptance.json","attempt-result.json"];
for(const phase of ["compiler-before-native","compiler-after-native"]){for(const n of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+phase+"/"+n);expected.push(phase+".json");}
for(const stage of ["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"]){for(const n of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+stage+"/"+n);expected.push("stage-inputs/"+stage+".json","stage-results/"+stage+".json");}
ck("49 exact native names, all six serial bundles",expected.length===49&&new Set(observedNames).size===49&&same(expected.slice().sort(),observedNames.slice().sort()));
const NC=JSON.parse(I.native_actual.output_contract.body);
ck("native output contract same49",NC.native_success_file_count===49&&S.output_raw_contract.success_native_files===49&&S.output_raw_contract.separate_original_host_binding_files===2);
has("bounded actual partial versus full success",V,['native.files.length>0&&native.files.length<=49','(e.terminal_outcome!=="SUCCESS"||native.files.length===49)','native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0','new Set(nativeNames).size===nativeNames.length','if(e.terminal_outcome==="SUCCESS")same(nativeNames.slice().sort()']);
has("custody and proof authority separated",V,['parentCustody.native_admission===false','spec.parent.root_native_admission===null&&spec.parent.independent_native_review===null','spec.accepted_next18.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"','custody_only_parent:spec.parent.artifact','native_admission:false,p196:"UNRESOLVED"']);
ck("exact native context27/66->27/70->29/72",S.counts.parent_objects===27&&S.counts.parent_context_files===66&&S.counts.initial_context_files===70&&S.counts.final_objects===29&&S.counts.final_context_files===72&&same(S.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:34,native_stages:6}));
ck("native1200/prior0 and no custody-object installs",same(S.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&S.component.native_prior_debits.wall_seconds===0&&S.component.native_prior_debits.cpu_seconds===0&&S.counts.audit_objects_installed===0&&S.counts.remaining3_objects_installed===0&&S.counts.retained352_objects_installed===0);
has("source/native/primary mandatory step gates",V,['for(const n of [2,3,5,6])','if(e.terminal_outcome==="SUCCESS")req(job.steps.some(x=>x.number===4','source.value.selected_files===26','c.whole_audit_verified===true&&c.retained_compact320_verified===true&&c.native_acceptance===false']);
ck("producer primary precedes companion",W.indexOf("id: primary")<W.indexOf("id: compact")&&W.includes("always() && steps.primary.outcome == 'success'")&&W.includes("steps.compact.outputs.selected == 'true'"));
ck("optional steps do not change job native outcome",(W.match(/continue-on-error: true/g)||[]).length===2);
has("producer exact companion outputs",Q,['"status":"SELECTED_COMPLETE_COMPANION"','"complete_artifact_regular_files":len(selected)+1','"primary_artifact_id":int(artifact_id)','"native_acceptance":False','"status":"OMITTED_NO_PARTIAL_COMPANION_SELECTION"','"primary_retained":True,"native_acceptance_changed":False']);
has("host handles optional upload independently",V,['SELECTED_BUT_NO_COMPANION_ARTIFACT','OMITTED_NO_PARTIAL_COMPANION_SELECTION','manifest_body_held:false,manifest_body_in_primary:false','o.primary_artifact_id===primary.id','if(companion){req(job.steps.some(x=>x.number===8','else req(companion===null','does_not_change_native_acceptance:true']);
has("primary exact metadata and raw upload join",V,['arts.length>=1&&arts.length<=2','art.workflow_run.id===e.run_id&&art.workflow_run.head_sha===e.source_commit','arts.filter(x=>x.name===primaryName).length===1','uploaded(primary)','Artifact ID is '+ '"', 'I.original_log.body.includes(art.digest.slice(7))']);
ck("optional contract does not retrofit manifest into primary",C.optional_companion.requires_primary_upload_success===true&&C.optional_companion.manifest_body_held===false&&C.optional_companion.optional_upload_failure_blocks_native_or_primary_acceptance===false&&C.validation_boundary.partial_output_never_full_native_admission===true);
has("no output-payload custody overclaim",V,['I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false','primary_binding_body:"ARTIFACT_ONLY"','object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED"','binding_export_report_raw_body:"NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM"']);
ck("selected code is source-only function declarations",V.startsWith("function verifyFull34PostAuditActualHostBoundary(")&&D.startsWith("function decodeFull34PostAuditBindingOriginals(")&&!/\b(fetch|XMLHttpRequest|execSync|spawnSync)\s*\(/.test(V+D));
ck("source-only contract no actual bodies",index.current_execution===null&&index.current_originals===null&&index.current_artifacts===null&&index.current_native_admission===null);
return {schema:"p196-independent-full34-post-audit-host-control-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_CURRENT_ACTUAL_INVOCATION",checks_passed:checks.length,checks_failed:0,checks,selected:index.selected,producer:index.producer,inverse_counts:inv.counts,native_scope:index.scope,
operations:P.operations,review_limits:["No selected actual verifier, binding decoder, native decoder, synthetic fixture, author391 or old native171 suite was invoked.","JavaScript syntax was compiled without invoking either selected function. All source and complete inverse joins were inspected independently.","This host boundary requires both original component bindings and a nonempty complete exported native subset. Earlier infrastructure failures missing those originals remain rejected, not fabricated or classified as native failures.","The legacy return native31_files_added is retained only as a zero-added field; actual producer reports native_raw_members_added0 and full success requires49+2.","The separate unchanged native1e786 remains necessary for theorem admission. Output ZIP, object and manifest bytes remain artifact-only until separately acquired."],authorship:P.authorship};
}
