function verifyFoundationFull93ActualHostBoundary(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error("Foundation full93 host: "+m);checks.push(m);};
req(I&&I.schema==="p196-foundation-full93-actual-host-input-v1","Exact full93 actual host input schema");
const FIXED={"directory":"research/checkpoints/serotine90-zero-gap-predecessor/foundation-full93-post-full34-recovery-host","host":{"bytes":104482,"computed_git_blob":"a1d6a73d2853113cd28861c11146a6c3da6856eb","sha256":"a4c239ab5017c7324075b8a3b8422d8830d869b5034f40756ce08f9149d695f3"},"spec":{"bytes":79892,"computed_git_blob":"62f476f3fefef666dab8c168bcab9f91f7a7f66f","sha256":"ea4b3064b22d34fe0ec91e008e3054eb867555e23ed71e4e0a58f647d6fe406f"},"workflow":{"bytes":3236,"computed_git_blob":"e0563c61e3054667575dbba1b4c9f2a490902075","sha256":"8e5d973b579465df8c0ccc4b05e8b3fffcaddceaf6f75366911cf839fa45047c"},"inactive":{"bytes":805,"computed_git_blob":"cc2e671144a3b281c743de244fbc83b77e598e9e","sha256":"f2197dcd4323f1468bf23e80a049c59ff67ab9f75dcb70a4db9a660a87d93d2a"},"native_scope":{"bytes":99219,"computed_git_blob":"7e1852c933a6c9db6e76d712cbcadd9e88443432","sha256":"ac6d7c0f94d047098aaa48cb66644e1239b93d08db250052ff746a9e8dacddac"},"native_template":{"bytes":2872,"computed_git_blob":"b7835502248a22725001c504a094659da27df04d","sha256":"70acedcd36f380c0d9fdcb94022251a7522e4bc3fe56b276cb9498586628f812"}};
const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
function norm(r){
 req(r&&typeof r==="object","Complete byte record");
 const sizes=["bytes","size"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]);
 const hashes=["computed_git_blob","git_blob"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]);
 req(sizes.length>0&&sizes.every(x=>Number.isSafeInteger(x)&&x>=0&&x===sizes[0])&&hashes.length>0&&hashes.every(x=>/^[0-9a-f]{40}$/.test(x)&&x===hashes[0])&&/^[0-9a-f]{64}$/.test(r.sha256),"Unambiguous full byte identity");
 return{bytes:sizes[0],computed_git_blob:hashes[0],sha256:r.sha256};
}
function text(p,label){
 req(p&&typeof p.body==="string",label+" complete text");
 const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);
 checks.push(label+" exact whole bytes");return U.parseLosslessJSON(p.body).value;
}
function code(p,pin,label){
 req(p&&typeof p.body==="string",label+" complete source");
 const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);
 req(id.computed_git_blob===pin,label+" exact selected identity");return p.body;
}

function authored(p,label){
 req(p&&typeof p.body==="string",label+" complete authored text");
 const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);
 const value=JSON.parse(p.body);req(value&&typeof value==="object"&&!Array.isArray(value),label+" retained authored object");return value;
}
function replaceOnce(body,oldValue,newValue,label){
 const at=body.indexOf(oldValue);req(at>=0&&body.indexOf(oldValue,at+oldValue.length)<0,label+" exact single source span");
 return body.slice(0,at)+newValue+body.slice(at+oldValue.length);
}
const baselineSpec=text(I.baseline_host_spec,"fixed parameterized host specification");
U.assertIdentity(norm(I.baseline_host_spec.record),FIXED.spec,"Fixed parameterized full93 spec");
const baselineHost=code(I.baseline_host_source,FIXED.host.computed_git_blob,"fixed parameterized host");
const baselineWorkflow=code(I.baseline_host_workflow,FIXED.workflow.computed_git_blob,"fixed parameterized workflow");
const baselineInactive=text(I.baseline_inactive_activation,"fixed parameterized inactive activation");
U.assertIdentity(norm(I.baseline_inactive_activation.record),FIXED.inactive,"Fixed inactive activation pin");
const spec=text(I.host_spec,"actual bound host specification");
req(spec.schema==="p196-foundation-full93-post-full34-recovery-host-spec-v1"&&spec.state==="ROOT_BOUND_ONE_SUCCESSFUL_FULL34_RECOVERY_PRIMARY_FOR_FOUNDATION_FULL93","Only a bound successful-recovery current route");
const parentDynamic=["source_commit","base_commit","run_id","job_id","attempt","artifact","artifact_name","binding_record","regular_files","payload_files","root_custody_review_record","independent_custody_review_record","outcome","native_attempt_record","native_acceptance_record"];
same(Object.keys(spec.parent).sort(),Object.keys(baselineSpec.parent).sort(),"No parent schema fields added or removed");
const restoredSpec=JSON.parse(I.host_spec.body);
restoredSpec.state=baselineSpec.state;
for(const key of parentDynamic)restoredSpec.parent[key]=baselineSpec.parent[key];
same(restoredSpec,baselineSpec,"Only exact parent-observation slots and bound state differ from reviewed source");
req(Object.values(spec.future).every(v=>v===null),"Current execution is bound by activation, not invented in source spec");
const p=spec.parent;
for(const k of ["source_commit","base_commit"])req(typeof p[k]==="string"&&/^[0-9a-f]{40}$/.test(p[k]),"Observed successful parent "+k);
for(const k of ["run_id","job_id"])req(Number.isSafeInteger(p[k])&&p[k]>0,"Observed parent "+k);
req(p.attempt===1&&Number.isSafeInteger(p.artifact.id)&&p.artifact.id>0&&Number.isSafeInteger(p.artifact.bytes)&&p.artifact.bytes>0&&p.artifact.bytes<=spec.limits.parent_max_archive_bytes&&/^[0-9a-f]{64}$/.test(p.artifact.sha256),"Observed sole current parent artifact");
req(p.artifact_name==="a0-full34-recovery366-"+p.run_id+"-1","Exact full34 recovery primary artifact name");
for(const k of ["binding_record","root_custody_review_record","independent_custody_review_record","native_attempt_record","native_acceptance_record"])norm(p[k]);
req(Number.isSafeInteger(p.payload_files)&&p.payload_files>0&&p.payload_files<spec.limits.parent_zip_entries&&p.regular_files===p.payload_files+1,"Observed whole parent member cardinality");
same(p.outcome,{terminal_conclusion:"success",host_status:"A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED",native_attempt_status:"A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED",component_started:true,component_closed:true},"Only genuinely successful full34 recovery supplies this route");
req(p.native_admission_record===null,"No full34 mathematical object or admission enters base25 restoration");
req(![spec.failed366.artifact.id,spec.retained_audit.artifact.id,spec.nested356.artifact.id,spec.nested356.compact_descriptor.artifact_id,spec.nested356.compact_descriptor.primary_artifact_id].includes(p.artifact.id),"No historical endpoint relabelled as current");
authored(I.parent_custody_review,"Root genuine successful-parent custody review");
authored(I.parent_custody_peer,"independent genuine successful-parent custody review");
U.assertIdentity(norm(I.parent_custody_review.record),norm(p.root_custody_review_record),"Whole genuine Root parent authority pinned in selected spec");
U.assertIdentity(norm(I.parent_custody_peer.record),norm(p.independent_custody_review_record),"Whole genuine independent parent authority pinned in selected spec");
req(norm(I.parent_custody_review.record).computed_git_blob!==norm(I.parent_custody_peer.record).computed_git_blob,"Root and independent authority are distinct full records");
const expectedHost=replaceOnce(baselineHost,'SPEC_GIT = "'+FIXED.spec.computed_git_blob+'"','SPEC_GIT = "'+norm(I.host_spec.record).computed_git_blob+'"',"Only bound spec pin changes host source");
req(code(I.host_source,norm(I.host_source.record).computed_git_blob,"actual bound host")===expectedHost,"Whole host source equals exact reviewed logic with one spec pin");
let expectedWorkflow=replaceOnce(baselineWorkflow,FIXED.host.computed_git_blob,norm(I.host_source.record).computed_git_blob,"Workflow host pin propagation");
expectedWorkflow=replaceOnce(expectedWorkflow,FIXED.spec.computed_git_blob,norm(I.host_spec.record).computed_git_blob,"Workflow spec pin propagation");
req(code(I.host_workflow,norm(I.host_workflow.record).computed_git_blob,"actual bound workflow")===expectedWorkflow,"Whole workflow differs only by two dependent source pins");
const inactive=text(I.inactive_activation,"actual clean-base inactive activation");
const expectedInactive={...baselineInactive,controller_git_blob:norm(I.host_source.record).computed_git_blob,spec_git_blob:norm(I.host_spec.record).computed_git_blob,workflow_git_blob:norm(I.host_workflow.record).computed_git_blob,parent_artifact_id:p.artifact.id};
same(inactive,expectedInactive,"Exact inactive binding-only source successor");
const scope=text(I.component_scope,"literal full93 native scope");
U.assertIdentity(norm(I.component_scope.record),FIXED.native_scope,"Exact full93 scope identity");
const template=text(I.component_binding_template,"literal full93 inactive native binding");
U.assertIdentity(norm(I.component_binding_template.record),FIXED.native_template,"Exact full93 native template");
same(scope.counts,spec.component.native_counts,"Unchanged two-module three-endpoint native counts");
req(scope.counts.fresh_modules===2&&scope.counts.new_full_endpoints===3&&scope.counts.explicit_arguments===93&&scope.counts.native_stages===6,"Exactly full24 plus full25/full44 and six native stages");
same(scope.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[24],[25,44]],"Literal complete interface arities");
same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"One cumulative1200 native group");
same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Zero prior full93 native costs");
same(spec.native_group_caps,scope.native_group_caps,"Host/native cumulative group equality");
same(spec.native_prior_debits,scope.prior_native_costs,"Host/native zero prior debit equality");
req(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true,"Recorded nominal limits and actual8GiB/oneCPU scope");
req(spec.counts.retained_parent_objects===25&&spec.counts.retained_parent_context_files===60&&spec.counts.initial_context_files===64&&spec.counts.final_context_objects===27&&spec.counts.final_context_files===66,"Exact25/60 to25/64 to27/66 context");
for(const k of ["accepted_native_reruns","new_parent_objects_installed","whole356_archive_copies","older352_349_extractions","whole_audit_archive_copies","historical_archive_endpoint_requests","whole366_archive_copies"])req(spec.counts[k]===0,"Zero repeated native or older-archive operation "+k);
req(spec.counts.whole_current_archives_retained===1&&spec.counts.local_compact_zip_extractions===1,"One current custody and one exact local compact extraction");
req(spec.output_raw_contract.native_success_files===49&&spec.output_raw_contract.separate_host_binding_files===2&&spec.output_raw_contract.whole_primary_only===true&&spec.output_raw_contract.optional_companion===false,"Native49 plus two separate binding originals; selected source is primary-only");
req(spec.paths.archive==="original/current-full34-recovery-primary.zip"&&spec.paths.compact_zip==="retained/compact320.zip"&&spec.producer.whole_current366_member==="original/current366-primary.zip"&&spec.failed366.nested_audit_member==="original/current-audit-primary.zip"&&spec.audit_producer.whole356_member==="original/current356-primary.zip"&&spec.nested356.compact_member==="retained/compact320.zip","Literal current-recovery to failed366 to audit362 to356 to compact route");
req(spec.limits.parent_max_archive_bytes===18253611008&&spec.limits.collection_total_bytes===23622320128&&spec.limits.collection_file_limit===8192,"Finite17GiB intake and22GiB custody bounds");
const jobs=text(I.terminal_jobs,"terminal jobs"),activation=text(I.activation,"current activation");
authored(I.root_source_review,"Root current source review");authored(I.fresh_clearance,"fresh sole-current-parent clearance");
req(I.original_log&&typeof I.original_log.body==="string","Complete genuine original LOG");
const logId=U.rawIdentity(U.utf8Encode(I.original_log.body,33554432));U.assertIdentity(logId,norm(I.original_log.record),"Whole original LOG");
const e=I.execution;
req(e&&e.attempt===1&&Number.isSafeInteger(e.run_id)&&e.run_id>0&&Number.isSafeInteger(e.job_id)&&e.job_id>0&&/^[0-9a-f]{40}$/.test(e.source_commit)&&/^[0-9a-f]{40}$/.test(e.base_commit),"Observed current execution");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current execution differs from successful parent");
req(typeof I.runner_temp==="string"&&/^\/[^\\\0\r\n]+$/.test(I.runner_temp)&&!I.runner_temp.endsWith("/")&&!I.runner_temp.split("/").some(x=>x==="."||x===".."),"Safe actual runner root");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Sole terminal job");
const job=jobs.jobs[0];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch,"Original terminal source/run/job/attempt");
req(job.status==="completed"&&["success","failure"].includes(job.conclusion)&&e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE"),"Genuine terminal outcome");
req(job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Current workflow and display job");
for(const n of [2,3,5,6])req(job.steps.some(x=>x.number===n&&x.status==="completed"&&x.conclusion==="success"),"Required source/primary custody step "+n);
if(e.terminal_outcome==="SUCCESS")req(job.steps.some(x=>x.number===4&&x.status==="completed"&&x.conclusion==="success"),"Actual native host step succeeded");
const expectedActivation={...inactive,state:"ROOT_BOUND_ONE_SUCCESSFUL_FULL34_RECOVERY_PRIMARY_FOR_FOUNDATION_FULL93",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob};
same(activation,expectedActivation,"Exact current activation from clean inactive template");
req(Array.isArray(I.activation_delta)&&I.activation_delta.length===2&&I.activation_delta.some(x=>x.path===spec.workflow.active_path&&x.before===null&&x.after.sha===activation.workflow_git_blob)&&I.activation_delta.some(x=>x.path===spec.workflow.activation_path&&x.before.sha===norm(I.inactive_activation.record).computed_git_blob&&x.after.sha===norm(I.activation.record).computed_git_blob),"Exactly two activation paths");
const native=text(I.native_decoder,"saved generic native decoder result"),bindings=text(I.binding_decoder,"saved binding decoder result");
U.assertIdentity(norm(native.original_log),norm(I.original_log.record),"Native decoded originals use same whole LOG");
U.assertIdentity(norm(bindings.original_log),norm(I.original_log.record),"Separate binding originals use same whole LOG");
const expectedNativeMembers=["stages/compiler-before-native/started.json","stages/compiler-before-native/process-result.json","stages/compiler-before-native/stdout.bin","stages/compiler-before-native/stderr.bin","compiler-before-native.json","stages/compiler-after-native/started.json","stages/compiler-after-native/process-result.json","stages/compiler-after-native/stdout.bin","stages/compiler-after-native/stderr.bin","compiler-after-native.json","stages/01-compile/started.json","stages/01-compile/process-result.json","stages/01-compile/stdout.bin","stages/01-compile/stderr.bin","stage-inputs/01-compile.json","stage-results/01-compile.json","stages/02-replay/started.json","stages/02-replay/process-result.json","stages/02-replay/stdout.bin","stages/02-replay/stderr.bin","stage-inputs/02-replay.json","stage-results/02-replay.json","stages/03-audit/started.json","stages/03-audit/process-result.json","stages/03-audit/stdout.bin","stages/03-audit/stderr.bin","stage-inputs/03-audit.json","stage-results/03-audit.json","stages/04-compile/started.json","stages/04-compile/process-result.json","stages/04-compile/stdout.bin","stages/04-compile/stderr.bin","stage-inputs/04-compile.json","stage-results/04-compile.json","stages/05-replay/started.json","stages/05-replay/process-result.json","stages/05-replay/stdout.bin","stages/05-replay/stderr.bin","stage-inputs/05-replay.json","stage-results/05-replay.json","stages/06-audit/started.json","stages/06-audit/process-result.json","stages/06-audit/stdout.bin","stages/06-audit/stderr.bin","stage-inputs/06-audit.json","stage-results/06-audit.json","foundation-full93-parent-validation.json","foundation-full93-acceptance.json","attempt-result.json"];
req(native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&Array.isArray(native.files)&&native.files.length>0&&native.files.length<=49,"Bounded complete native original transfers");
req(Array.isArray(native.errors)&&native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0&&native.raw_bytes===native.files.reduce((s,f)=>s+norm(f.record).bytes,0)&&Number.isSafeInteger(native.chunk_records)&&native.chunk_records>0,"No corrupt/missing/incomplete exported transfers");
const nativeNames=native.files.map(f=>f.member);
req(new Set(nativeNames).size===nativeNames.length&&nativeNames.every(n=>expectedNativeMembers.includes(n)),"Only literal prospective native49 member names");
if(e.terminal_outcome==="SUCCESS")same(nativeNames.slice().sort(),expectedNativeMembers.slice().sort(),"Exactly49 full-success native originals");
const names=["receipts/current-component-binding.json","receipts/materialized-component-binding.json"];
req(bindings.schema==="p196-foundation-full93-host-binding-originals-decoded-v1"&&bindings.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&bindings.files.length===2&&bindings.incomplete.length===0&&bindings.native_raw_members_added===0,"Both separate binding originals without adding native members");
same(bindings.files.map(f=>f.member).sort(),names.slice().sort(),"Exact two original binding names");
const values={};
for(const name of names){
 const f=bindings.files.find(x=>x.member===name);values[name]=text({body:f.body,record:f.record},"Original component binding "+name);
 const b=values[name];
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(b[k],e[k],"Binding actual execution "+name+" "+k);
 req(b.workflow_name===spec.workflow.name&&b.job_name===spec.workflow.job_key&&b.root_input_review===activation.root_host_review,"Binding workflow and Root source review "+name);
 req(b.schema==="p196-compact25-foundation-full93-run-binding-v1"&&b.state==="ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_FOUNDATION_FULL93"&&b.supplier_mode==="RESTORE_ACCEPTED25_BUILD_FOUNDATION_FULL93"&&b.provider_requests_by_component===0,"Exact active full93 native binding "+name);
 U.assertIdentity(norm(b.controller_record),norm(spec.component.controller),"Literal native controller "+name);
 U.assertIdentity(norm(b.scope_record),norm(spec.component.scope),"Literal native scope "+name);
 same(b.parent,scope.admitted_parent,"Unchanged admitted base25 authority "+name);
 same(b.compact_parent,spec.nested356.compact_descriptor,"Exact original compact320 local authority "+name);
}
const root=values[names[0]],bound=values[names[1]];
same(Object.keys(root).sort(),Object.keys(template).sort(),"Root binding exact inactive native fields");
same(Object.keys(bound).sort(),Object.keys(root).sort(),"Materialized binding exact Root fields");
const currentFields=["state","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody","whole_compact_carrier_custody","compact_parent"];
for(const k of Object.keys(template))if(!currentFields.includes(k))same(root[k],template[k],"Literal unchanged native template field "+k);
for(const k of ["input_root","runtime_root","whole_current_carrier_custody"])req(root[k]===null,"Original binding pre-materialization NULL "+k);
req(root.whole_compact_carrier_custody===I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.compact_zip,"Exact compact custody path");
for(const k of Object.keys(root))if(!["input_root","runtime_root","whole_current_carrier_custody"].includes(k))same(bound[k],root[k],"Only three materialization substitutions "+k);
req(bound.input_root===I.runner_temp+"/"+scope.paths.input_directory&&bound.runtime_root===I.runner_temp+"/"+scope.paths.runtime_directory&&bound.whole_current_carrier_custody===root.whole_compact_carrier_custody,"Exact effective input/runtime/compact paths");
req(bindings.reports.length===1,"One genuine separate-binding export report");
const report=bindings.reports[0].report;
req(report.schema==="p196-foundation-full93-post-full34-recovery-host-original-component-bindings-export-v1"&&report.status==="ALL_TWO_ORIGINAL_BINDINGS_EXPORTED"&&report.source_commit===e.source_commit&&report.run_id===String(e.run_id)&&report.attempt===String(e.attempt),"Exact binding exporter schema and environment-string identity");
same(report.caps,spec.host_binding_export,"Exact finite binding-export contract");
req(report.native_raw_members_added===0&&report.original_bytes_rewritten===0&&report.missing_originals_synthesized===0&&report.provider_requests===0&&report.native_processes===0&&report.native_acceptance_claimed===false,"Zero added native frames, synthesis, provider or process operation");
req(report.missing_originals.length===0&&report.export_errors.length===0,"Complete originals export");
same(Object.keys(report.files).sort(),names.slice().sort(),"Exporter report exact two originals");
for(const name of names)U.assertIdentity(norm(report.files[name]),norm(bindings.files.find(f=>f.member===name).record),"Report original "+name);
req(report.raw_original_bytes_read===bindings.files.reduce((s,f)=>s+norm(f.record).bytes,0)&&report.raw_original_bytes_read<=2097152&&report.raw_frame_console_bytes<=4194304,"Bounded exact original binding bytes");
const lines=I.original_log.body.split(/\r?\n/);
function marker(name,required=true){
 const prefix=name+" ";
 const matches=lines.map(line=>line.replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T\S+\s/,"")).filter(line=>line.startsWith(prefix));
 req(matches.length===(required?1:Math.min(matches.length,1)),"At most one exact "+name+" marker");
 if(!matches.length)return null;
 const raw=matches[0].slice(prefix.length);return{raw,record:U.rawIdentity(U.utf8Encode(raw,33554432)),value:U.parseLosslessJSON(raw).value};
}
const source=marker("FOUNDATION93_CURRENT_FULL34_RECOVERY_SOURCE"),custody=marker("FOUNDATION93_CURRENT_FULL34_RECOVERY_CUSTODY");
const hostFailure=marker("FOUNDATION93_CURRENT_FULL34_RECOVERY_HOST_FAILURE",false);
req(source.value.status==="EXACT_SOURCE_GATE_PASSED"&&source.value.source_commit===e.source_commit&&source.value.selected_files===16&&source.value.provider_requests===0,"Exact11 runtime plus host/spec/workflow and two parent-authority source gate");
req(source.value.source_compiles===2&&source.value.object_replays===2&&source.value.full_audits===2&&source.value.explicit_arguments===93,"Actual full24 then full69 native source scope");
if(e.terminal_outcome==="SUCCESS")req(hostFailure===null,"Successful current host emitted no host failure");
const c=custody.value;
req(c.status==="COMPLETE_OUTPUT_INVENTORY"&&Number.isSafeInteger(c.files)&&c.files>66&&c.files<=spec.limits.collection_file_limit&&c.custody_errors===0&&c.unverified_files===0&&c.fallback_upload_paths.length===0,"Reported complete bounded current primary inventory");
norm(c.binding_record);
req(c.whole_current_full34_verified===true&&c.retained_compact320_verified===true&&c.native_acceptance===false,"Current outer and exact compact custody report without native proof credit");
same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one current parent intake");
const artifactOriginal=text(I.artifacts_metadata_original,"genuine current artifacts metadata");
same(artifactOriginal,I.artifacts_metadata,"Whole artifacts metadata wrapper");
const arts=I.artifacts_metadata.artifacts;
req(I.artifacts_metadata.total_count===1&&Array.isArray(arts)&&arts.length===1,"Selected source uploads one primary only");
const primary=arts[0];
req(!primary.expired&&Number.isSafeInteger(primary.id)&&primary.id>0&&Number.isSafeInteger(primary.size_in_bytes)&&primary.size_in_bytes>0&&/^sha256:[0-9a-f]{64}$/.test(primary.digest)&&primary.workflow_run.id===e.run_id&&primary.workflow_run.head_sha===e.source_commit,"Observed exact current primary metadata");
req(primary.name==="foundation-full93-post-full34-recovery-"+e.run_id+"-"+e.attempt,"Exact primary artifact name");
req(I.original_log.body.includes("Artifact ID is "+primary.id)&&I.original_log.body.includes(primary.digest.slice(7)),"Original upload receipt joins current primary metadata");
req(I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false,"Current output archive remains unrequested");
req(I.original_log_acquisition_requests===1,"Exactly one completed original LOG acquisition");
return{
 schema:"p196-foundation-full93-post-full34-recovery-actual-host-boundary-review-v1",
 status:"PASS_GENUINE_FOUNDATION_FULL93_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING",
 execution:e,checks,check_count:checks.length,original_log:I.original_log.record,terminal_jobs:I.terminal_jobs.record,
 activation:I.activation.record,inactive_activation:I.inactive_activation.record,
 host_source:I.host_source.record,host_spec:I.host_spec.record,host_workflow:I.host_workflow.record,
 reviewed_parameterized_sources:FIXED,binding_only_fields:parentDynamic,
 root_source_review:I.root_source_review.record,fresh_clearance:I.fresh_clearance.record,
 parent_custody_review:I.parent_custody_review.record,parent_custody_peer:I.parent_custody_peer.record,
 custody_parent:p,retained_failed366:spec.failed366.artifact,retained_audit:spec.retained_audit.artifact,
 mathematical_parent:scope.admitted_parent,full34_objects_imported_into_native_context:0,
 native_decoder:I.native_decoder.record,binding_decoder:I.binding_decoder.record,
 current_original_bindings:bindings.files.map(x=>({member:x.member,record:x.record})),
 original_markers:{source,custody,host_failure:hostFailure},artifacts_metadata:I.artifacts_metadata,primary_artifact:primary,
 native_scope:spec.component.native_counts,success_native_file_count:49,separate_original_bindings:2,
 optional_companion:{selected:false,artifact:null,scope:"PRIMARY_ONLY_FROZEN_SOURCE"},
 primary_binding_body:"ARTIFACT_ONLY",object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED",
 binding_export_report_raw_body:"NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM",
 output_zip_body_requests:0,original_job_log_requests:1,native_admission:false,p196:"UNRESOLVED"
};}
