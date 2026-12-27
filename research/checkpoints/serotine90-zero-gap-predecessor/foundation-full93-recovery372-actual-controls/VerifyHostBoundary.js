function verifyFoundationFull93Recovery372ActualHostBoundary(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error("Foundation full93 host: "+m);checks.push(m);};
req(I&&I.schema==="p196-foundation-full93-recovery372-actual-host-input-v1","Exact full93 actual host input schema");
const FIXED={"directory":"research/checkpoints/serotine90-zero-gap-predecessor/foundation-full93-post-full34-recovery-host","host":{"bytes":104482,"computed_git_blob":"a1d6a73d2853113cd28861c11146a6c3da6856eb","sha256":"a4c239ab5017c7324075b8a3b8422d8830d869b5034f40756ce08f9149d695f3"},"spec":{"bytes":79892,"computed_git_blob":"62f476f3fefef666dab8c168bcab9f91f7a7f66f","sha256":"ea4b3064b22d34fe0ec91e008e3054eb867555e23ed71e4e0a58f647d6fe406f"},"workflow":{"bytes":3236,"computed_git_blob":"e0563c61e3054667575dbba1b4c9f2a490902075","sha256":"8e5d973b579465df8c0ccc4b05e8b3fffcaddceaf6f75366911cf839fa45047c"},"inactive":{"bytes":805,"computed_git_blob":"cc2e671144a3b281c743de244fbc83b77e598e9e","sha256":"f2197dcd4323f1468bf23e80a049c59ff67ab9f75dcb70a4db9a660a87d93d2a"},"native_scope":{"bytes":99219,"computed_git_blob":"7e1852c933a6c9db6e76d712cbcadd9e88443432","sha256":"ac6d7c0f94d047098aaa48cb66644e1239b93d08db250052ff746a9e8dacddac"},"native_template":{"bytes":2872,"computed_git_blob":"b7835502248a22725001c504a094659da27df04d","sha256":"70acedcd36f380c0d9fdcb94022251a7522e4bc3fe56b276cb9498586628f812"}};
const SELECTED={"host":{"bytes":125248,"computed_git_blob":"87c136d33c3abeecda996620f6e0ad76cbe92203","sha256":"5363e4e7392cf27b3efebbf59b96e34ff315c01a56c20e874c5c47a6204bafe7"},"spec":{"bytes":99227,"computed_git_blob":"2274947371eea72022898e8610eee7705e14880f","sha256":"aa21bc2ce9f8ecb61a2a0bbcb5a2b1dc9bcf0f6617a45fa3789a5282ef697541"},"workflow":{"bytes":4958,"computed_git_blob":"f55f0110401a983375cb064e9ee33133526c4b66","sha256":"86b40c7aab4fc3f8ed832eed7998fcc361dcaaf31dd902285aed6820b5a161c7"},"inactive":{"bytes":801,"computed_git_blob":"a5033819e27764d19ae771be03094b04413eea53","sha256":"d1301fa7bf1a87b0bc948455dd07a837fb1c331c1b93420478a548b46c1cdba4"},"selector":{"bytes":11813,"computed_git_blob":"8c742785f74958b282a58c90c81f0ad21bd3f3fe","sha256":"2aa6f359e1c0cfa100ab4a92c4849e7b138bf848196aebc2139c152ce82721ec"}};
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
const baselineSpec=text(I.baseline_host_spec,"historical parameterized host specification");
U.assertIdentity(norm(I.baseline_host_spec.record),FIXED.spec,"Historical parameterized full93 spec");
code(I.baseline_host_source,FIXED.host.computed_git_blob,"historical parameterized host");
code(I.baseline_host_workflow,FIXED.workflow.computed_git_blob,"historical parameterized workflow");
text(I.baseline_inactive_activation,"historical parameterized inactive activation");
U.assertIdentity(norm(I.baseline_inactive_activation.record),FIXED.inactive,"Historical inactive activation pin");
const spec=text(I.host_spec,"literal recovery372 host specification");
U.assertIdentity(norm(I.host_spec.record),SELECTED.spec,"Exact reviewed recovery372 specification");
req(spec.schema==="p196-foundation-full93-recovery372-host-spec-v1"&&spec.state==="ROOT_BOUND_ONE_FAILED372_PRIMARY_FOR_FOUNDATION_FULL93","Only the explicit failed372 current-custody route");
code(I.host_source,SELECTED.host.computed_git_blob,"literal recovery372 host");
code(I.host_workflow,SELECTED.workflow.computed_git_blob,"literal recovery372 workflow");
code(I.host_selector,SELECTED.selector.computed_git_blob,"literal recovery372 optional selector");
req(spec.source_files.length===12&&new Set(spec.source_files.map(r=>r.path)).size===12,"Twelve literal runtime source rows");
U.assertIdentity(norm(spec.runtime_companion.selected_source),SELECTED.selector,"Exact optional selector row");
const policy=spec.runtime_companion;
req(policy.schema==="p196-foundation93-runtime-only-companion-policy-v1"&&policy.enabled===true&&policy.post_primary_upload_only===true&&policy.requires_complete_collector===true&&policy.selection_required_for_native_success===false,"Optional selection occurs only after complete primary custody and is not native acceptance");
req(policy.original_primary_bytes_changed===false&&policy.native_scope_unchanged===true&&policy.provider_requests===0&&policy.native_processes===0&&policy.new_mathematical_credit===0,"No primary mutation, native change or companion proof credit");
req(policy.complete_regular_files===3&&policy.complete_byte_cap===1073741824&&policy.selector_wall_seconds===180&&policy.selector_external_timeout_seconds===180&&policy.selector_external_cleanup_seconds===3,"Fixed three-file one-GiB 180-second optional selection");
req(policy.directory==="p196-foundation93-runtime-companion"&&policy.manifest_member==="selection.json"&&policy.compact_member==="retained/compact320.zip"&&policy.binding_member==="primary-artifact-bindings.original.json"&&policy.artifact_name_prefix==="foundation-full93-runtime-","Exact runtime-only companion names");
req(policy.current_artifact===null&&policy.current_manifest_record===null&&policy.current_selection===null,"No prospective companion identity or outcome in selected source");
U.assertIdentity(norm(policy.compact_record),{bytes:622486777,computed_git_blob:"23b23a543042e4c1725fe5554f66bb1b58b9f63f",sha256:"5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"},"Exact literal retained compact320 identity");
req(Object.values(spec.future).every(v=>v===null),"Current execution is bound by activation, not invented in source spec");
const p=spec.current372,retained=spec.parent;
for(const k of ["source_commit","base_commit"])req(typeof p[k]==="string"&&/^[0-9a-f]{40}$/.test(p[k]),"Genuine failed372 "+k);
for(const k of ["run_id","job_id"])req(Number.isSafeInteger(p[k])&&p[k]>0,"Genuine failed372 "+k);
req(p.source_commit==="b35862168665d7e9561091675b697b2263745e48"&&p.base_commit==="100387d18bb58e44e54b564c4143c8ecc6b0960a"&&p.run_id===52114242993&&p.job_id===161144045714&&p.attempt===1,"Literal original372 execution");
same(p.artifact,{id:17977269883,bytes:9081714150,sha256:"db7fbb27d30a713b98962b36ed841d8a77a8f6d08f57462d01fcbd45b8ed7012"},"Exact sole current372 primary");
req(p.artifact.bytes<=spec.limits.parent_max_archive_bytes&&p.artifact_name==="foundation-full93-post-full34-recovery-52114242993-1","Bounded failed372 artifact identity");
req(p.payload_files===68&&p.regular_files===69&&p.regular_files===p.payload_files+1,"Genuine68 payloads plus original binding");
same(p.outcome,{terminal_conclusion:"failure",host_status:"FAILED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE",failure:{type:"KeyError",message:"'current_primary_artifact'"},component_started:false,component_closed:false,native_failure:null,native_attempt_present:false,native_acceptance_present:false,current_component_binding_present:false,materialized_component_binding_present:false,native_wall_debit:0,native_cpu_debit:0},"Historical failure remains pre-native and supplies no proof credit");
const parentRoot=authored(I.parent_custody_review,"Root genuine pre-native372 failure authority");
const parentPeer=authored(I.parent_custody_peer,"independent genuine pre-native372 failure authority");
U.assertIdentity(norm(I.parent_custody_review.record),norm(p.root_custody_review_record),"Whole Root372 authority pinned in selected spec");
U.assertIdentity(norm(I.parent_custody_peer.record),norm(p.independent_custody_review_record),"Whole independent372 authority pinned in selected spec");
req(norm(I.parent_custody_review.record).computed_git_blob==="4071f7a4c37f8f317c58d4628f61654dce0f4cd2"&&norm(I.parent_custody_peer.record).computed_git_blob==="77b5517ac9ad30d173576f5e15480f5e3f46050f","Exact Root63 and peer623 records");
const oldExecution={source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:p.attempt};
req(parentRoot.schema==="p196-full93-prenative-failure-root-review-v1"&&parentRoot.status==="VERIFIED_PRE_NATIVE_FAILURE_NO_MATHEMATICAL_ADMISSION","Literal Root failure-review schema/status");
same(parentRoot.execution,oldExecution,"Root372 five-field original execution");
req(parentRoot.native_processes===0&&parentRoot.native_wall_debit===0&&parentRoot.native_cpu_debit===0&&parentRoot.new_mathematical_credit===0&&parentRoot.parent369_endpoint_state==="CONSUMED_ONCE_CLOSED","No previous native process, debit or new proof credit");
same(parentRoot.new_primary,{...p.artifact,name:p.artifact_name},"Root372 original primary descriptor");
U.assertIdentity(norm(parentRoot.new_primary_binding),norm(p.binding_record),"Root372 original binding identity");
req(parentPeer.schema==="p196-foundation-full93-actual372-independent-diagnostic-review-v1"&&parentPeer.status==="PASS_INDEPENDENT_ACTUAL372_PRE_NATIVE_FAILURE_REPORTED_COMPLETE_CUSTODY_NO_PROOF_CREDIT","Literal independent diagnostic schema/status");
same(parentPeer.execution,{...oldExecution,terminal_outcome:"FAILURE"},"Peer372 six-field original execution");
req(parentPeer.conclusion.native_started===false&&parentPeer.conclusion.native_acceptance===false&&parentPeer.conclusion.full_batch_acceptance===false,"Independent372 failure is not accepted mathematics");
for(const k of ["source_compiles","same_object_replays","full_audits","compiler_observations","new_mathematical_endpoints","added_native_wall_debit","added_native_cpu_debit"])req(parentPeer.conclusion[k]===0,"Original372 no-native conclusion "+k);
U.assertIdentity(norm(parentPeer.custody.binding_record),norm(p.binding_record),"Peer372 original binding identity");
req(parentPeer.custody.payload_files===p.payload_files&&parentPeer.custody.regular_files_including_binding===p.regular_files&&parentPeer.custody.runtime_companion===null,"Peer372 complete custody and omitted runtime companion");
req(parentPeer.custody.output_primary.id===p.artifact.id&&parentPeer.custody.output_primary.size_in_bytes===p.artifact.bytes&&parentPeer.custody.output_primary.digest==="sha256:"+p.artifact.sha256,"Peer372 exact current input archive");
authored(I.retained_full34_custody_review,"Root genuine retained369 custody review");
authored(I.retained_full34_custody_peer,"independent genuine retained369 custody review");
U.assertIdentity(norm(I.retained_full34_custody_review.record),norm(retained.root_custody_review_record),"Whole retained369 Root custody authority");
U.assertIdentity(norm(I.retained_full34_custody_peer.record),norm(retained.independent_custody_review_record),"Whole retained369 independent custody authority");
req(norm(I.retained_full34_custody_review.record).computed_git_blob==="dcf05cce5d5fdcc25d3860fbf0846473f6f0f77c"&&norm(I.retained_full34_custody_peer.record).computed_git_blob==="7bb07cccedcc7277dff66d252c0e781947a8929d","Retained369 custody is a separate historical authority");
same(retained.outcome,{terminal_conclusion:"success",host_status:"A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED",native_attempt_status:"A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED",component_started:true,component_closed:true},"Retained369 success remains distinct from failed372");
req(retained.native_admission_record===null&&retained.artifact.id===17975892589&&retained.artifact.id!==p.artifact.id,"No retained full34 proof object or old endpoint is current native authority");
req(![retained.artifact.id,spec.failed366.artifact.id,spec.retained_audit.artifact.id,spec.nested356.artifact.id,spec.nested356.compact_descriptor.artifact_id,spec.nested356.compact_descriptor.primary_artifact_id].includes(p.artifact.id),"No historical endpoint relabeled as current372");
const inactive=text(I.inactive_activation,"literal recovery372 clean-base inactive activation");
U.assertIdentity(norm(I.inactive_activation.record),SELECTED.inactive,"Exact recovery inactive activation source");
req(inactive.schema==="p196-foundation-full93-recovery372-activation-v1"&&inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.parent_artifact_id===p.artifact.id,"Literal inactive current372 binding");
for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])req(inactive[k]===null,"Current activation remains outside frozen source "+k);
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
for(const k of ["accepted_native_reruns","new_parent_objects_installed","whole356_archive_copies","older352_349_extractions","whole_audit_archive_copies","historical_archive_endpoint_requests","whole366_archive_copies","whole369_archive_copies","old_full93_native_stages"])req(spec.counts[k]===0,"Zero repeated native or older-archive operation "+k);
req(spec.counts.whole_current_archives_retained===1&&spec.counts.local_compact_zip_extractions===1,"One current custody and one exact local compact extraction");
req(spec.output_raw_contract.native_success_files===49&&spec.output_raw_contract.separate_host_binding_files===2&&spec.output_raw_contract.whole_primary_only===false&&spec.output_raw_contract.optional_companion===true,"Literal native49 plus two binding originals with a separate optional custody artifact");
req(spec.paths.output_directory==="p196-foundation-full93-recovery372-evidence"&&spec.paths.archive==="original/current372-primary.zip"&&spec.current372.whole_full34_member==="original/current-full34-recovery-primary.zip"&&spec.paths.compact_zip==="retained/compact320.zip"&&spec.producer.whole_current366_member==="original/current366-primary.zip"&&spec.failed366.nested_audit_member==="original/current-audit-primary.zip"&&spec.audit_producer.whole356_member==="original/current356-primary.zip"&&spec.nested356.compact_member==="retained/compact320.zip","Literal current372 to virtual369 to failed366 to audit362 to356 to compact route");
req(spec.limits.parent_max_archive_bytes===18253611008&&spec.limits.collection_total_bytes===23622320128&&spec.limits.collection_file_limit===8192,"Finite17GiB intake and22GiB custody bounds");
const jobs=text(I.terminal_jobs,"terminal jobs"),activation=text(I.activation,"current activation");
authored(I.root_source_review,"Root current source review");authored(I.fresh_clearance,"fresh sole-current-parent clearance");
req(I.original_log&&typeof I.original_log.body==="string","Complete genuine original LOG");
const logId=U.rawIdentity(U.utf8Encode(I.original_log.body,33554432));U.assertIdentity(logId,norm(I.original_log.record),"Whole original LOG");
const e=I.execution;
req(e&&e.attempt===1&&Number.isSafeInteger(e.run_id)&&e.run_id>0&&Number.isSafeInteger(e.job_id)&&e.job_id>0&&/^[0-9a-f]{40}$/.test(e.source_commit)&&/^[0-9a-f]{40}$/.test(e.base_commit),"Observed current execution");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id&&e.source_commit!==retained.source_commit&&e.run_id!==retained.run_id&&e.job_id!==retained.job_id,"Current execution differs from failed372 and retained successful369");
req(typeof I.runner_temp==="string"&&/^\/[^\\\0\r\n]+$/.test(I.runner_temp)&&!I.runner_temp.endsWith("/")&&!I.runner_temp.split("/").some(x=>x==="."||x===".."),"Safe actual runner root");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Sole terminal job");
const job=jobs.jobs[0];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch,"Original terminal source/run/job/attempt");
req(job.status==="completed"&&["success","failure"].includes(job.conclusion)&&e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE"),"Genuine terminal outcome");
req(job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Current workflow and display job");
for(const n of [2,3,5,6])req(job.steps.some(x=>x.number===n&&x.status==="completed"&&x.conclusion==="success"),"Required source/primary custody step "+n);
if(e.terminal_outcome==="SUCCESS")req(job.steps.some(x=>x.number===4&&x.status==="completed"&&x.conclusion==="success"),"Actual native host step succeeded");
const expectedActivation={...inactive,state:"ROOT_BOUND_ONE_FAILED372_PRIMARY_FOR_FOUNDATION_FULL93",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob};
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
const source=marker("FOUNDATION93_RECOVERY372_SOURCE"),custody=marker("FOUNDATION93_RECOVERY372_CUSTODY");
const hostFailure=marker("FOUNDATION93_RECOVERY372_HOST_FAILURE",false);
req(source.value.status==="EXACT_SOURCE_GATE_PASSED"&&source.value.source_commit===e.source_commit&&source.value.selected_files===21&&source.value.provider_requests===0,"Exact12 runtime plus host/spec/workflow, two369 and four372 historical authority source gate");
req(source.value.source_compiles===2&&source.value.object_replays===2&&source.value.full_audits===2&&source.value.explicit_arguments===93,"Actual full24 then full69 native source scope");
if(e.terminal_outcome==="SUCCESS")req(hostFailure===null,"Successful current host emitted no host failure");
const c=custody.value;
req(c.status==="COMPLETE_OUTPUT_INVENTORY"&&Number.isSafeInteger(c.files)&&c.files>66&&c.files<=spec.limits.collection_file_limit&&c.custody_errors===0&&c.unverified_files===0&&c.fallback_upload_paths.length===0,"Reported complete bounded current primary inventory");
norm(c.binding_record);
req(c.whole_current372_verified===true&&c.retained_compact320_verified===true&&c.native_acceptance===false,"Current outer and exact compact custody report without native proof credit");
same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one current parent intake");
const artifactOriginal=text(I.artifacts_metadata_original,"genuine current artifacts metadata");
same(artifactOriginal,I.artifacts_metadata,"Whole artifacts metadata wrapper");
const arts=I.artifacts_metadata.artifacts;
req(Array.isArray(arts)&&I.artifacts_metadata.total_count===arts.length&&arts.length>=1&&arts.length<=2,"Complete current metadata contains one primary and at most one optional runtime artifact");
const primaryName="foundation-full93-recovery372-"+e.run_id+"-"+e.attempt;
const runtimeName=policy.artifact_name_prefix+e.run_id+"-"+e.attempt;
const primaryRows=arts.filter(a=>a.name===primaryName),runtimeRows=arts.filter(a=>a.name===runtimeName);
req(primaryRows.length===1&&runtimeRows.length<=1&&primaryRows.length+runtimeRows.length===arts.length,"Only exact distinct primary and optional artifact names");
req(new Set(arts.map(a=>a.id)).size===arts.length,"No artifact identity is reused");
const primary=primaryRows[0],runtimeArtifact=runtimeRows.length?runtimeRows[0]:null;
for(const a of arts){
 req(a.expired===false&&Number.isSafeInteger(a.id)&&a.id>0&&Number.isSafeInteger(a.size_in_bytes)&&a.size_in_bytes>0&&/^sha256:[0-9a-f]{64}$/.test(a.digest)&&a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit,"Observed current artifact metadata "+a.name);
 req(I.original_log.body.includes("Artifact ID is "+a.id)&&I.original_log.body.includes(a.digest.slice(7)),"Original upload receipt joins metadata "+a.name);
}
const runtimeSelection=marker("FOUNDATION93_RUNTIME_COMPACT",false);
const selectorStep=job.steps.find(x=>x.number===7),runtimeUploadStep=job.steps.find(x=>x.number===8);
req(selectorStep&&selectorStep.name==="Select exact runtime companion after complete primary custody"&&selectorStep.status==="completed"&&runtimeUploadStep&&runtimeUploadStep.name==="Upload complete runtime-only companion"&&runtimeUploadStep.status==="completed","Exact terminal optional step records");
let optionalStatus="NO_SELECTOR_MARKER_OR_RUNTIME_ARTIFACT";
let optionalManifestRecord=null,optionalUncompressedBytes=null;
if(runtimeSelection){
 const r=runtimeSelection.value;
 req(r&&r.provider_requests===0&&r.native_processes===0&&r.primary_retained===true,"Optional marker retains primary and reports zero provider/native operations");
 if(r.status==="SELECTED_COMPLETE_RUNTIME_COMPANION"){
  req(r.primary_artifact_id===primary.id&&r.complete_artifact_regular_files===3&&r.native_acceptance===false,"Selection marker joins exact primary, three files and no native credit");
  optionalManifestRecord=norm(r.manifest_record);
  req(optionalManifestRecord.bytes>0&&optionalManifestRecord.bytes<=1048576,"Bounded selector-reported manifest identity only");
  const bindingRecord=norm(r.primary_binding_record);
  req(bindingRecord.bytes>0&&bindingRecord.bytes<=8388608,"Bounded selector-reported whole primary binding");
  U.assertIdentity(bindingRecord,norm(c.binding_record),"Optional selection uses the same complete primary binding");
  U.assertIdentity(norm(r.compact_record),norm(policy.compact_record),"Optional selection uses exact retained compact320 bytes");
  optionalUncompressedBytes=norm(r.compact_record).bytes+bindingRecord.bytes+optionalManifestRecord.bytes;
  req(Number.isSafeInteger(r.complete_uncompressed_bytes)&&r.complete_uncompressed_bytes===optionalUncompressedBytes&&optionalUncompressedBytes<=policy.complete_byte_cap,"Exact marker-reported three-file byte total within one GiB");
  optionalStatus=runtimeArtifact?"SELECTED_AND_UPLOADED_METADATA_ONLY":"SELECTED_BUT_NO_RUNTIME_ARTIFACT_OBSERVED";
 }else{
  req(r.status==="OMITTED_NO_RUNTIME_COMPANION"&&r.native_acceptance_changed===false&&r.partial_owned_directory_may_remain_unuploaded===true,"Exact optional omission qualification");
  req(r.failure&&typeof r.failure.type==="string"&&typeof r.failure.message==="string"&&Array.from(r.failure.message).length<=1000,"Genuine bounded selector omission reason");
  req(runtimeArtifact===null,"Omission marker has no uploaded runtime artifact");
  optionalStatus="OMITTED_NO_RUNTIME_COMPANION";
 }
}else req(runtimeArtifact===null,"No runtime artifact without its genuine complete selector marker");
if(runtimeArtifact){
 req(runtimeSelection&&runtimeSelection.value.status==="SELECTED_COMPLETE_RUNTIME_COMPANION"&&selectorStep.conclusion==="success"&&runtimeUploadStep.conclusion==="success","Uploaded companion requires successful exact selection and upload steps");
}else req(runtimeUploadStep.conclusion!=="success","No success claim for an unobserved optional upload");
const optionalCompanion={
 status:optionalStatus,selection_marker:runtimeSelection,artifact:runtimeArtifact,
 selector_step:selectorStep,upload_step:runtimeUploadStep,
 manifest_record:optionalManifestRecord,manifest_body_held:false,
 manifest_body_in_primary:false,manifest_identity_is_selector_report_only:true,
 complete_uncompressed_bytes_reported:optionalUncompressedBytes,
 artifact_payload_acquired:false,archive_payload_identity_authenticated:false,
 exact_member_bijection_verified_from_archive:false,
 native_admission_affected:false,new_mathematical_credit:0,
 original_primary_mutated:false,current_archive_requests:0
};
req(I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false,"Current output archive remains unrequested");
req(I.original_log_acquisition_requests===1,"Exactly one completed original LOG acquisition");
return{
 schema:"p196-foundation-full93-recovery372-actual-host-boundary-review-v1",
 status:"PASS_GENUINE_FOUNDATION_FULL93_RECOVERY372_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING",
 execution:e,checks,check_count:checks.length,original_log:I.original_log.record,terminal_jobs:I.terminal_jobs.record,
 activation:I.activation.record,inactive_activation:I.inactive_activation.record,
 host_source:I.host_source.record,host_spec:I.host_spec.record,host_workflow:I.host_workflow.record,host_selector:I.host_selector.record,
 reviewed_parameterized_sources:FIXED,selected_recovery372_sources:SELECTED,post_review_spec_mutations_allowed:[],
 root_source_review:I.root_source_review.record,fresh_clearance:I.fresh_clearance.record,
 parent_custody_review:I.parent_custody_review.record,parent_custody_peer:I.parent_custody_peer.record,
 retained_full34_custody_review:I.retained_full34_custody_review.record,retained_full34_custody_peer:I.retained_full34_custody_peer.record,
 custody_parent:p,retained_successful_full34:retained,retained_failed366:spec.failed366.artifact,retained_audit:spec.retained_audit.artifact,
 original372_native_debit:{wall_seconds:0,cpu_seconds:0,basis:"NO_NATIVE_PROCESS_STARTED_NOT_A_MEASURED_PROCESS_COUNTER"},
 mathematical_parent:scope.admitted_parent,full34_objects_imported_into_native_context:0,
 native_decoder:I.native_decoder.record,binding_decoder:I.binding_decoder.record,
 current_original_bindings:bindings.files.map(x=>({member:x.member,record:x.record})),
 original_markers:{source,custody,host_failure:hostFailure},artifacts_metadata:I.artifacts_metadata,primary_artifact:primary,
 native_scope:spec.component.native_counts,success_native_file_count:49,separate_original_bindings:2,
 optional_companion:optionalCompanion,
 primary_binding_body:"ARTIFACT_ONLY",object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED",
 binding_export_report_raw_body:"NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM",
 output_zip_body_requests:0,original_job_log_requests:1,native_admission:false,p196:"UNRESOLVED"
};}
