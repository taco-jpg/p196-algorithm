function verifyRemainingTwoCurrent391Outer(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error('Remaining-two actual outer: '+m);checks.push(m);};
const FIXED={"host_source":{"bytes":86462,"computed_git_blob":"177f731551fdc9edd2ac233021e584b53b22292b","sha256":"b853a66b07d48b67cd84e8f6f4298b786255d81688e60a1ead615c015db22555"},"host_spec":{"bytes":53159,"computed_git_blob":"81b9841ad3bbdad34deeb84aaac4e78c28e1ff78","sha256":"ecffba27daa143329d14083be0e4526ea28728a958b6643566cf3eac4dd67c27"},"host_workflow":{"bytes":3360,"computed_git_blob":"597eb1ee3ef6c2f24a57fad2b57a96a64bbd84ab","sha256":"be4c0c006cbce0f01637f8f0ddd2333faf354739cddd1c3eb0655457a9e9bbcd"},"inactive_activation":{"bytes":860,"computed_git_blob":"542e3dcb6ed362409f8d61bc47f259495a56d111","sha256":"3426ab947a697bc0a232576f892aad0a9d6b08c16a8cbabbb39b5045c69ec9c4"},"native_controller":{"bytes":27458,"computed_git_blob":"af8118189fc6fa5d61b9c6a8d3321217af5eba09","sha256":"fe21aaaa501199b7b767f624476cbd0833a06cb6e201bfa5b2f3e95fdc2cc54c"},"native_scope":{"bytes":75235,"computed_git_blob":"c14bab37835f9813e4a0f6632fbb636e910024af","sha256":"f95641e5e70c613b3d079a8c8aac08b7bb65a16f2489e3832a0385040097eca3"},"native_inactive":{"bytes":1511,"computed_git_blob":"d0152e66c3b04e12fdb9066e9932a5b406f586b5","sha256":"e3eae41358356cbcfe2407c200fd574fdc6d2c953ea74fd03960ecff65272c3b"},"parent_authority":{"bytes":28614,"computed_git_blob":"b6fe6400cfa719ab471bea1ef00a966f88e44662","sha256":"66291a2f4a45408dcfd8cb37695ebf7f86a157b78c7d42e089fcb8f1a8ed155b"},"parent_peer":{"bytes":45081,"computed_git_blob":"cf43740d6192936a207f984d212e359c4e8eba87","sha256":"f238385a8c3320362b4407b3706f5f834caa34435b829a0ab411ad39c1b188f9"}};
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

/* Exact original-byte helpers retained from the accepted current391 outer reader. */
const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
const safeInt=(x,min=0)=>Number.isSafeInteger(x)&&x>=min;
const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
const safeAbs=x=>typeof x==="string"&&/^\/[^\\\0\r\n]+$/.test(x)&&!x.endsWith("/")&&!x.split("/").some(p=>p==="."||p==="..");
const nativePin=r=>{const p=norm(r);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};};
const empty=x=>Array.isArray(x)&&x.length===0;


req(I&&I.schema==="p196-critical-ancestry-remaining2-current391-actual-host-input-v1","Exact remaining-two actual host input");
same(Object.keys(I.fixed).sort(),Object.keys(FIXED).sort(),"Exact frozen source role set");
for(const [role,pin] of Object.entries(FIXED)){
 code(I.fixed[role],pin.computed_git_blob,"Fixed "+role);
 U.assertIdentity(norm(I.fixed[role].record),pin,"Selected whole source "+role);
}
const spec=text(I.fixed.host_spec,"Frozen direct391 host specification");
const scope=text(I.fixed.native_scope,"Frozen remaining-two native scope");
const nativeTemplate=text(I.fixed.native_inactive,"Frozen remaining-two inactive native binding");
const inactive=text(I.fixed.inactive_activation,"Frozen inactive host activation");
const authority=authored(I.fixed.parent_authority,"Final current391 Root authority");
const peer=authored(I.fixed.parent_peer,"Independent current391 completed-prefix admission");
const p=spec.parent;
req(spec.schema==="p196-critical-ancestry-remaining2-current391-host-spec-v1","Exact direct391 host schema");
req(authority.state==="ROOT_AND_PEER_REVIEWED_CURRENT391_FIRST_TRIPLE_ONLY"&&authority.full_batch_admission===false,"Accepted first module only in parent authority");
same(authority.execution,scope.parent391.execution,"Native parent execution equals exact accepted-prefix authority");
same(Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion"].map(k=>[k,p[k]])),authority.execution,"Host parent execution equals authority");
same(p.artifact,{id:authority.artifact.id,bytes:authority.artifact.bytes,sha256:authority.artifact.sha256},"Host sole391 artifact");
U.assertIdentity(norm(p.recovery_authority_record),FIXED.parent_authority,"Host final authority identity");
U.assertIdentity(norm(p.root_admission_record),FIXED.parent_authority,"Direct root admission uses final authority");
U.assertIdentity(norm(p.independent_review_record),FIXED.parent_peer,"Host exact peer identity");
U.assertIdentity(norm(scope.parent391.root_admission_record),FIXED.parent_authority,"Native exact final Root identity");
U.assertIdentity(norm(scope.parent391.independent_review_record),FIXED.parent_peer,"Native exact peer identity");
for(const [key,role] of [["controller","native_controller"],["scope","native_scope"],["inactive_binding","native_inactive"]])U.assertIdentity(norm(spec.component[key]),FIXED[role],"Host/native source join "+key);
same(scope.prior_native_costs,{attempts:3,wall_seconds:201,cpu_seconds:152},"Exact conservative prior3/201/152");
same(spec.native_prior_debits,scope.prior_native_costs,"Host and native prior charge");
same(authority.charged_prior_native_costs,scope.prior_native_costs,"Final authority prior charge");
same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged finite native group caps");
same(spec.native_group_caps,scope.native_group_caps,"Host and native group caps");
same(spec.native_limits,scope.limits,"Host and native process limits");
same(spec.runtime,scope.runtime,"Host and native exact runtime");
same(Object.fromEntries(Object.entries(spec.accepted_context).map(([k,v])=>[k,norm(v)])),Object.fromEntries(Object.entries(scope.parent391.accepted_context).map(([k,v])=>[k,norm(v)])),"Host exact five accepted context files");
same(Object.fromEntries(Object.entries(spec.accepted_context).map(([k,v])=>[k,nativePin(v)])),authority.accepted_context,"Final five-file projection");
same(spec.excluded_uncompiled_context_paths,authority.excluded_uncompiled_context_paths,"Four pending texts excluded from accepted input");
req(Object.keys(spec.accepted_context).length===5&&Object.keys(spec.accepted_context).filter(k=>k.endsWith(".olean")).length===2,"Exactly two accepted objects and five accepted files");
req(spec.counts.new_modules===2&&spec.counts.full_endpoints===4&&spec.counts.explicit_arguments===15&&spec.counts.native_stages===6&&spec.counts.success_native_originals===49&&spec.counts.direct_input_files===41,"Exact remaining two full4/15 six-stage scope");
req(scope.targets.length===2&&scope.infrastructure.length===0,"Exactly two fresh targets and no infrastructure compile");
req(scope.output_contract.success_raw_members===49&&scope.output_contract.separate_host_originals===2,"Separate49+2 original contract");
for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])req(scope.counts[k]===0,"No duplicated accepted work "+k);
req(peer.status==="PASS_INDEPENDENT_EXACT_FIRST_MODULE_TWO_FULL_ENDPOINTS_ONLY"&&peer.whole_component_admission===false,"Exact independent first-only admission");
const stage03=text(authority.original_stage03_original,"Whole original accepted stage03");
U.assertIdentity(norm(authority.original_stage03_record),norm(authority.original_stage03_original.record),"Original stage03 byte identity");
req(Object.keys(stage03.context_after).length===9,"Whole original nine-file epoch retained");
for(const [key,pin] of Object.entries(spec.accepted_context))U.assertIdentity(norm(stage03.context_after[key]),norm(pin),"Accepted projection of original epoch "+key);
same(Object.keys(stage03.context_after).filter(k=>!own(spec.accepted_context,k)).sort(),spec.excluded_uncompiled_context_paths.slice().sort(),"Only uncompiled texts omitted from accepted projection");

const e=I.execution;
req(e&&hex40(e.source_commit)&&hex40(e.base_commit)&&safeInt(e.run_id,1)&&safeInt(e.job_id,1)&&e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Explicit genuine current execution");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current ancestry execution differs from current391 accepted-prefix producer");
const actualPathsObserved=safeAbs(I.runner_temp)&&typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath);
req((I.runner_temp===null||safeAbs(I.runner_temp))&&(I.os_defpath===null||(typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath)))&&(actualPathsObserved||e.terminal_outcome==="FAILURE"),"Original runner paths, or explicit unavailable fields in a failed run");
const jobs=text(I.terminal_jobs,"Whole genuine current terminal jobs");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Sole current terminal job");
const job=jobs.jobs[0];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch&&job.status==="completed"&&["success","failure"].includes(job.conclusion),"Current actual source/run/job/attempt/terminal metadata");
req(e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")&&job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Expected terminal outcome and exact workflow/display job");
req(Array.isArray(job.steps),"Original current job steps");
const titles={checkout:"Checkout exact isolated sources",source:"Verify exact remaining-two scope and current391 admission before any request",native:"Authenticate one current391 primary and run only the remaining two triples",collect:"Preserve whole current391 and complete or partial current originals",upload:"Upload whole current391 primary and remaining-two evidence"};
const steps={};
for(const [role,title]of Object.entries(titles)){
 const rows=job.steps.filter(r=>r.name===title);req(rows.length===1,"One current step "+role);steps[role]=rows[0];
}
req(Object.values(steps).every(s=>s.status==="completed"),"All terminal step records completed");
if(e.terminal_outcome==="SUCCESS")req(Object.values(steps).every(s=>s.conclusion==="success"),"All source/native/preservation/upload steps succeeded");
const rootSourceReview=authored(I.root_source_review,"Whole actual Root source review");
req(rootSourceReview.schema==="p196-root179-remaining2-complete-source-approval-v1"&&rootSourceReview.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION","Literal Root source approval");
same(rootSourceReview.selected,FIXED,"Root source approval selects this complete frozen source set");
req(rootSourceReview.native_runs===0&&rootSourceReview.original_archive_requests===0,"Source approval precedes native and original intake");
const clearance=authored(I.fresh_clearance,"Whole actual sole-current391 clearance");
req(clearance.schema==="p196-root179-remaining2-current391-first-intake-clearance-v1"&&clearance.status==="FRESH_METADATA_CONFIRMED_ORIGINAL391_UNREQUESTED","Literal first-intake clearance");
req(clearance.base_commit===e.base_commit&&clearance.parent_artifact.id===p.artifact.id&&clearance.parent_artifact.bytes===p.artifact.bytes&&clearance.parent_artifact.sha256===p.artifact.sha256,"Clearance exact current391 subject and clean base");
U.assertIdentity(norm(clearance.parent_authority_record),FIXED.parent_authority,"Clearance final391 authority");
req(clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false,"No prior current391 original request in this continuation");

const activation=text(I.activation,"Whole actual activation original");
same(activation,{...inactive,state:"ROOT_BOUND_CURRENT391_FIRST_PREFIX_FOR_REMAINING_TWO",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob},"Exact actual activation from inactive clean-base binding");
req(I.activation_delta&&I.activation_delta.source_commit===e.source_commit&&Array.isArray(I.activation_delta.parents),"Explicit Root-derived activation commit observation");
same(I.activation_delta.parents,[e.base_commit],"Exactly one clean-base parent");
const delta=I.activation_delta.changes;
req(Array.isArray(delta)&&delta.length===2&&new Set(delta.map(r=>r.path)).size===2,"Exactly two activation changes");
const activeRow=delta.find(r=>r.path===spec.workflow.active_path),activationRow=delta.find(r=>r.path===spec.workflow.activation_path);
req(activeRow&&activeRow.before===null&&activeRow.after&&activeRow.after.sha===activation.workflow_git_blob,"Add only the exact reviewed workflow");
req(activationRow&&activationRow.before&&activationRow.before.sha===norm(I.fixed.inactive_activation.record).computed_git_blob&&activationRow.after&&activationRow.after.sha===norm(I.activation.record).computed_git_blob,"Replace only the exact inactive activation");
req(I.original_log&&typeof I.original_log.body==="string","Whole genuine original current job LOG");
const logBytes=U.utf8Encode(I.original_log.body,33554432),logRecord=U.rawIdentity(logBytes);
U.assertIdentity(logRecord,norm(I.original_log.record),"Whole original current LOG");
req(safeInt(I.original_log_acquisition_requests,1),"Explicit initiated original LOG acquisition count, never invented uniqueness");
req(I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false,"Current output archive payload remains unrequested/unheld");
const lines=I.original_log.body.split("\n");
const clean=line=>line.replace(/\r$/,"").replace(/^[ \t]*(?:\uFEFF[ \t]*)?/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");
function marker(name,required=false){
 const prefix=name+" ",rows=lines.map(clean).filter(l=>l.startsWith(prefix));
 req(rows.length<2&&(!required||rows.length===1),"At most one exact current marker "+name);
 if(!rows.length)return null;
 const raw=rows[0].slice(prefix.length),bytes=U.utf8Encode(raw,4194304);
 return {raw,record:U.rawIdentity(bytes),value:U.parseLosslessJSON(raw).value,frame_bytes:U.utf8Encode(rows[0]+"\n",4194304).length};
}


const source=marker("ANCESTRY_REMAINING2_SOURCE"),custody=marker("ANCESTRY_REMAINING2_CUSTODY"),hostFailure=marker("ANCESTRY_REMAINING2_HOST_FAILURE"),attemptMarker=marker("ANCESTRY_REMAINING2_ATTEMPT");
if(source){
 const s=source.value;
 req(s.status==="EXACT_SOURCE_GATE_PASSED"&&s.source_commit===e.source_commit&&s.selected_files===spec.source_preflight_count&&s.provider_requests===0,"Exact whole frozen source closure before intake");
 req(s.new_source_compiles===2&&s.same_object_replays===2&&s.full_audits===2&&s.full_endpoints===4&&s.explicit_arguments===15&&s.planned_accepted_context_objects===2,"Literal remaining-two source scope");
 for(const k of ["restored_project_objects","accepted_first_module_native_runs","older_archive_extractions"])req(s[k]===0,"Preflight before materialization "+k);
 req(steps.source.conclusion==="success","Source marker joins successful source step");
}
if(hostFailure)req(typeof hostFailure.value.type==="string"&&typeof hostFailure.value.message==="string","Whole original host failure diagnostic");
const c=custody?custody.value:null;
let completeCustody=false;
if(c){
 req(["COMPLETE_OUTPUT_INVENTORY","PARTIAL_OUTPUT_INVENTORY"].includes(c.status)&&safeInt(c.files)&&c.files<=spec.limits.collection_file_limit&&safeInt(c.unverified_files)&&safeInt(c.custody_errors)&&Array.isArray(c.fallback_upload_paths)&&c.native_acceptance===false,"Bounded original custody marker");
 req(norm(c.binding_record).bytes>0&&norm(c.binding_record).bytes<=spec.limits.primary_binding_bytes,"Output binding identity is bounded");
 if(c.request_counts!==null){
  same(Object.keys(c.request_counts).sort(),["current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers"],"Exact request counter fields");
  for(const v of Object.values(c.request_counts))req(safeInt(v)&&v<=1,"At most one current metadata/endpoint/storage request");
  req(c.request_counts.parent_storage_transfers<=c.request_counts.parent_archive_endpoint_requests,"Storage follows endpoint request");
 }
 completeCustody=c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.unverified_files===0&&c.custody_errors===0&&empty(c.fallback_upload_paths);
 if(completeCustody)req(steps.collect.conclusion==="success","Complete custody joins successful collection");
}

const artifacts=text(I.artifacts_metadata_original,"Whole genuine current artifact metadata");
req(Array.isArray(artifacts.artifacts)&&artifacts.total_count===artifacts.artifacts.length&&artifacts.total_count<=1,"Only current complete primary is possible; no optional output companion");
let primary=null;
if(artifacts.artifacts.length){
 primary=artifacts.artifacts[0];
 req(primary.name==="critical-ancestry-remaining2-current391-"+e.run_id+"-"+e.attempt&&safeInt(primary.id,1)&&safeInt(primary.size_in_bytes,1)&&primary.expired===false&&/^sha256:[0-9a-f]{64}$/.test(primary.digest),"Exact observed current primary artifact descriptor");
 req(primary.workflow_run.id===e.run_id&&primary.workflow_run.head_sha===e.source_commit&&primary.workflow_run.head_branch===spec.branch,"Current output artifact source/run/branch");
 req(primary.id!==p.artifact.id,"Current output differs from consumed391 parent");
 req(steps.upload.conclusion==="success"&&I.original_log.body.includes("Artifact ID is "+primary.id)&&I.original_log.body.includes(primary.digest.slice(7)),"Original upload receipt joins current artifact metadata");
}else req(steps.upload.conclusion!=="success","No successful artifact upload is inferred from absent metadata");
const native=text(I.native_decoder,"Whole saved generic native decoder result"),bindings=text(I.binding_decoder,"Whole saved separate binding/input decoder result");
U.assertIdentity(norm(native.original_log),logRecord,"Native extraction uses the same exact original LOG");
U.assertIdentity(norm(bindings.original_log),logRecord,"Binding/copy extraction uses the same exact original LOG");
req(native.schema==="p196-original18-native-raw-decoder-result-v1"&&Array.isArray(native.files)&&native.files.length<=49&&native.file_count===native.files.length,"Literal bounded native extraction index");
req(Array.isArray(native.errors)&&Array.isArray(native.missing_members)&&Array.isArray(native.incomplete_transfers)&&Array.isArray(native.summary_checks),"Complete native extraction diagnostics remain present");
req(native.native_acceptance===false&&native.provider_requests===0&&native.archive_requests===0&&native.native_actions===0,"Native decoder adds no proof/provider/native action");
const expectedNative=[...scope.output_contract.extra_native_members];
for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;expectedNative.push(n+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);}
for(let i=1;i<=6;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);for(const dir of ["stage-inputs","stage-results"])expectedNative.push(dir+"/"+n+".json");}
req(expectedNative.length===49&&new Set(expectedNative).size===49,"Exactly49 prospective native originals, both compiler bundles");
req(new Set(native.files.map(f=>f.member)).size===native.files.length,"Native extraction-index bijection");
const nativeFiles={},nativeValues={};
for(const file of native.files){
 req(expectedNative.includes(file.member)&&typeof file.base64==="string","Only literal native49 member names with canonical original bytes");
 const raw=U.decodeCanonicalBase64(file.base64);U.assertIdentity(U.rawIdentity(raw),norm(file.record),"Complete original native member "+file.member);
 req(raw.length<=8388608,"Existing generic decoder per-file bound");
 req(safeInt(file.begin_line,1)&&safeInt(file.complete_line,1)&&file.begin_line<file.complete_line&&file.complete_line<=lines.length,"Original native BEGIN/COMPLETE line indices "+file.member);
 const beginLine=clean(lines[file.begin_line-1]),completeLine=clean(lines[file.complete_line-1]);
 req(beginLine.startsWith("ORIGINAL18_NATIVE_RAW_BEGIN ")&&completeLine.startsWith("ORIGINAL18_NATIVE_RAW_COMPLETE "),"Indexed native frame types "+file.member);
 const begin=U.parseLosslessJSON(beginLine.slice("ORIGINAL18_NATIVE_RAW_BEGIN ".length)).value,complete=U.parseLosslessJSON(completeLine.slice("ORIGINAL18_NATIVE_RAW_COMPLETE ".length)).value;
 same(begin,complete,"Native original complete header equality "+file.member);
 req(begin.schema==="p196-original18-native-raw-export-file-v1"&&begin.raw_bytes_not_reserialized===true&&begin.transfer===file.transfer&&begin.member===file.member&&begin.chunk_bytes===32768&&begin.chunks===Math.ceil(raw.length/32768),"Exact indexed native header "+file.member);
 U.assertIdentity(norm(begin.record),norm(file.record),"Indexed native complete-file pin "+file.member);
 nativeFiles[file.member]={record:norm(file.record),base64:file.base64};
 if(file.member.endsWith(".json"))nativeValues[file.member]=U.parseLosslessJSON(U.utf8Decode(raw)).value;
}
req(native.raw_bytes===native.files.reduce((n,f)=>n+norm(f.record).bytes,0)&&native.raw_bytes<=25165824,"Exact complete native raw-byte total within original decoder bound");
const nativeTransportComplete=native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&empty(native.errors)&&empty(native.missing_members)&&empty(native.incomplete_transfers)&&native.summary_checks.every(x=>x.valid===true&&empty(x.unrecovered_completed_members));
const completeNative49=nativeTransportComplete&&native.files.length===49&&expectedNative.every(n=>own(nativeFiles,n));


const exportCfg=spec.host_binding_export;
same(exportCfg.members,["receipts/current-component-binding.json","receipts/host-current391-input-validation.json"],"Literal distinct binding/input member roles");
req(bindings.schema==="p196-critical-ancestry-remaining2-host-binding-input-originals-decoded-v1"&&bindings.source_commit===e.source_commit&&bindings.run_id===e.run_id&&bindings.attempt===1,"Separate binding/input decoder current execution");
req(Array.isArray(bindings.files)&&bindings.files.length<=2&&new Set(bindings.files.map(f=>f.member)).size===bindings.files.length&&Array.isArray(bindings.incomplete)&&bindings.incomplete.length<=2&&Array.isArray(bindings.reports)&&bindings.reports.length<=1,"Complete bounded binding/input extraction diagnostics");
req(bindings.native_raw_members_added===0&&bindings.native_acceptance===false&&bindings.missing_bytes_synthesized===0,"Separate decoder adds no native members, proof or missing bytes");
const bindingFrames=[];
for(const line of lines.map(clean)){
 const m=/^ANCESTRY_REMAINING2_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT) (\{.*\})$/.exec(line);
 if(m)bindingFrames.push({kind:m[1],line,value:U.parseLosslessJSON(m[2]).value});
}
req(bindings.frame_count===bindingFrames.length&&bindings.frame_bytes===bindingFrames.reduce((n,r)=>n+U.utf8Encode(r.line+"\n").length,0)&&bindings.frame_count<=180&&bindings.frame_bytes<=exportCfg.console_bytes,"Exact bounded original binding/input console frame accounting");
const actualReports=bindingFrames.filter(f=>f.kind==="EXPORT").map(f=>f.value);
same(bindings.reports,actualReports,"Saved separate decoder report is the exact original EXPORT marker");
const originalBindings={};
for(const f of bindings.files){
 const slot=exportCfg.members.indexOf(f.member);
 req(slot>=0&&f.transfer_id===exportCfg.first_transfer_id+slot&&typeof f.body==="string","Exact binding/input transfer slot");
 const bytes=U.utf8Encode(f.body,exportCfg.per_file_bytes),record=U.rawIdentity(bytes);
 U.assertIdentity(record,norm(f.record),"Complete original binding/input bytes "+f.member);
 req(bytes.length>0,"Present binding/input is a whole nonempty JSON original");
 const rows=bindingFrames.filter(r=>r.value.transfer_id===f.transfer_id);
 const begin=rows.filter(r=>r.kind==="BEGIN"),complete=rows.filter(r=>r.kind==="COMPLETE"),chunks=rows.filter(r=>r.kind==="CHUNK");
 req(begin.length===1&&complete.length===1&&rows[0]===begin[0]&&rows[rows.length-1]===complete[0],"Exact ordered present binding/input BEGIN and COMPLETE");
 const b=begin[0].value,z={...complete[0].value};delete z.status;
 same(b,z,"Separate binding/input complete header equals BEGIN");
 req(complete[0].value.status==="COMPLETE_ORIGINAL_BYTES"&&b.schema===exportCfg.schema&&b.member===f.member&&b.source_commit===e.source_commit&&b.run_id===String(e.run_id)&&b.attempt==="1"&&b.native_acceptance_claimed===false,"Original binding/input header current source and string run");
 U.assertIdentity(norm(b.record),record,"Binding/copy original header byte identity");
 req(b.chunk_raw_bytes===exportCfg.chunk_raw_bytes&&b.chunks===Math.ceil(bytes.length/exportCfg.chunk_raw_bytes)&&chunks.length===b.chunks,"Complete exact binding/input chunk count");
 const reconstructed=new Uint8Array(bytes.length);
 for(let j=0;j<chunks.length;j++){
  const v=chunks[j].value;
  req(v.member===f.member&&v.transfer_id===f.transfer_id&&v.index===j&&v.count===b.chunks&&typeof v.base64==="string"&&v.base64.length<=exportCfg.chunk_base64_bytes,"Canonical ordered separate binding/input chunk");
  const chunk=U.decodeCanonicalBase64(v.base64);
  req(chunk.length===Math.min(exportCfg.chunk_raw_bytes,bytes.length-j*exportCfg.chunk_raw_bytes),"Exact separate chunk extent");
  reconstructed.set(chunk,j*exportCfg.chunk_raw_bytes);
 }
 req(U.equalBytes(reconstructed,bytes),"Complete binding/input output joins original console chunks without reserialization");
 originalBindings[f.member]={record,body:f.body,value:U.parseLosslessJSON(f.body).value};
}
req(bindings.raw_bytes===bindings.files.reduce((n,f)=>n+norm(f.record).bytes,0)&&bindings.raw_bytes<=exportCfg.total_original_bytes,"Exact aggregate separate original bytes");
const haveBoth=exportCfg.members.every(n=>own(originalBindings,n));
req(bindings.status===(haveBoth&&bindings.incomplete.length===0?"BOTH_BINDING_AND_INPUT_VALIDATION_ORIGINALS_COMPLETE":"ONLY_GENUINELY_COMPLETE_BINDING_INPUT_ORIGINALS_RETURNED"),"Honest complete versus partial binding/input decoder status");
let exportReport=null,exportReportRecord=null,completeBindingExport=false;
if(bindings.reports.length){
 const frame=bindings.reports[0],r=frame.report;
 req(frame.schema===exportCfg.schema&&frame.receipt===exportCfg.receipt&&r&&r.schema===exportCfg.schema,"Literal whole binding/input export report schema and receipt");
 norm(frame.record);exportReportRecord=norm(frame.record);exportReport=r;
 req(r.source_commit===e.source_commit&&r.run_id===String(e.run_id)&&r.attempt==="1","Original exporter current execution strings");
 same(r.caps,exportCfg,"Original exporter retains all literal finite caps");
 req(r.native_acceptance_claimed===false&&r.native_raw_members_added===0&&r.original_bytes_rewritten===0&&r.missing_originals_synthesized===0&&r.provider_requests===0&&r.native_processes===0,"Exporter reports no native members, synthesis, provider or native action");
 req(Array.isArray(r.missing_originals)&&Array.isArray(r.export_errors)&&safeInt(r.raw_original_bytes_read)&&r.raw_original_bytes_read>=bindings.raw_bytes&&r.raw_original_bytes_read<=exportCfg.total_original_bytes,"Original bounded full or partial export accounting");
 req(r.raw_frame_console_bytes===bindingFrames.filter(x=>x.kind!=="EXPORT").reduce((n,x)=>n+U.utf8Encode(x.line+"\n").length,0),"Original exporter reports its pre-EXPORT frame byte total");
 same(Object.keys(r.files).sort(),bindings.files.map(f=>f.member).sort(),"Exporter and decoder exact complete member bijection");
 for(const f of bindings.files)U.assertIdentity(norm(r.files[f.member]),norm(f.record),"Export report exact complete file "+f.member);
 req(r.missing_originals.every(n=>exportCfg.members.includes(n)&&!own(r.files,n))&&new Set(r.missing_originals).size===r.missing_originals.length,"Missing originals remain explicit and never supplied");
 completeBindingExport=haveBoth&&empty(bindings.incomplete)&&empty(r.missing_originals)&&empty(r.export_errors)&&r.status==="BOTH_CURRENT_BINDING_AND_INPUT_VALIDATION_ORIGINALS_EXPORTED";
 if(completeBindingExport)req(r.raw_original_bytes_read===bindings.raw_bytes,"Successful exporter exact raw total");
 else req(r.status==="PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE","Partial original exporter never claims both originals");
}
const currentBinding=originalBindings[exportCfg.members[0]]||null,inputOriginal=originalBindings[exportCfg.members[1]]||null;
const materialization=safeAbs(I.runner_temp)?{
 input_root:I.runner_temp+"/"+spec.paths.inputs_directory,
 runtime_root:I.runner_temp+"/"+spec.paths.runtime_directory,
 whole_current_carrier_custody:I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.archive
}:null;
let currentCarrier=null;


if(currentBinding){
 req(materialization!==null,"Current binding requires observed original runner paths");
 const b=currentBinding.value;currentCarrier=norm(b.current_carrier_record);
 req(currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256,"Whole current391 matches selected primary");
 const expected={...nativeTemplate,schema:spec.component.binding_schema,state:spec.component.active_state,supplier_mode:spec.component.supplier_mode,
  source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:1,
  workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,
  root_input_review:norm(I.root_source_review.record).computed_git_blob,current_host_source_review:norm(I.root_source_review.record).computed_git_blob,
  ...materialization,current_carrier_record:nativePin(currentCarrier),host_input_validation_record:b.host_input_validation_record,
  root_parent_admission_record:nativePin(p.root_admission_record),independent_parent_review_record:nativePin(p.independent_review_record),
  provider_requests_by_component:0,accepted_dependency_native_runs:0,current_native_prior_attempts:3};
 same(b,expected,"Exact 24-field native binding with only authorized runtime substitutions");
 req(Object.keys(b).length===24,"Exact current binding field count");
 req(norm(b.host_input_validation_record).bytes>0&&norm(b.host_input_validation_record).bytes<=spec.host_binding_export.per_file_bytes,"Whole direct input original fits frozen bound");
 if(inputOriginal)U.assertIdentity(norm(b.host_input_validation_record),inputOriginal.record,"Native binding joins exact separate input validation");
 req(source!==null&&steps.source.conclusion==="success","Current binding follows exact source preflight");
}
if(inputOriginal){
 const r=inputOriginal.value;
 req(r.schema===spec.input_validation.schema&&r.status===spec.input_validation.status,"Exact whole direct391 input-validation schema/status");
 const execution5=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]]));
 same(r.current_execution,execution5,"Input receipt exact current execution");
 same(r.parent_execution,authority.execution,"Input receipt exact prior execution");
 req(r.root_input_review===norm(I.root_source_review.record).computed_git_blob&&r.current_host_source_review===r.root_input_review,"Input receipt exact Root source approval");
 req(materialization!==null&&r.whole_current_carrier_custody===materialization.whole_current_carrier_custody,"Whole391 physical carrier path");
 const pin=norm(r.current_carrier_record);
 req(pin.bytes===p.artifact.bytes&&pin.sha256===p.artifact.sha256,"Input receipt selected whole391 identity");
 if(currentCarrier)U.assertIdentity(pin,currentCarrier,"Current binding/input join same whole carrier");else currentCarrier=pin;
 U.assertIdentity(norm(r.primary_binding_record),norm(p.primary_binding_record),"Whole391 original binding identity");
 same(r.parent_artifact,p.artifact,"Input receipt exact prior artifact");
 req(r.payload_files===417&&r.regular_files===418&&r.all_original_members_authenticated===true,"All417 payload and one binding authenticated");
 for(const [key,expected]of [["root_admission_record",p.root_admission_record],["independent_review_record",p.independent_review_record],["current391_authority_record",p.recovery_authority_record],["original_stage03_record",p.original_stage03_record]])U.assertIdentity(norm(r[key]),norm(expected),"Exact current391 input authority "+key);
 same(r.original_stage03_context,stage03.context_after,"Complete lossless original stage03 nine-file epoch");
 const expectedContext=Object.fromEntries(Object.entries(spec.accepted_context).map(([k,v])=>[k,nativePin(v)]));
 same(r.accepted_context,expectedContext,"Exactly the accepted two objects/five files");
 req(r.accepted_context_objects===2&&r.accepted_context_files===5,"Input exact accepted context counts");
 same(r.excluded_uncompiled_context_paths,spec.excluded_uncompiled_context_paths,"Input excludes only original uncompiled text paths");
 for(const group of ["native_original_records","separate_original_records"])same(r[group],Object.fromEntries(Object.entries(p[group]).map(([k,v])=>[k,nativePin(v)])),"Input retains every exact original "+group);
 U.assertIdentity(norm(r.exact_runtime_zip_record),norm(spec.runtime_archive_record),"Exact already-retained runtime ZIP");
 const rm=r.runtime_materialization;
 req(rm&&rm.manifest_sha256===spec.runtime.manifest_sha256&&rm.regular_file_count===4672&&rm.runtime_root===materialization.runtime_root,"Exact local4672 runtime materialization");
 norm(rm.record);
 const expectedInputs={};
 for(const [key,pin]of Object.entries(spec.accepted_context))expectedInputs["context/"+key]=nativePin(pin);
 for(const [group,key]of [["native","native_original_records"],["host","separate_original_records"]])for(const [name,pin]of Object.entries(p[key]))expectedInputs["originals/"+group+"/"+name]=nativePin(pin);
 expectedInputs["authority/root-admission.json"]=nativePin(p.root_admission_record);
 expectedInputs["authority/independent-review.json"]=nativePin(p.independent_review_record);
 same(r.input_records_excluding_this_receipt,expectedInputs,"Exact40 supplied input identities before current validation");
 req(Object.keys(expectedInputs).length===40&&r.input_file_count===41,"Direct41 files including the unchanged original validation receipt");
 req(r.failed_stage04_process_is_null===true&&r.failed_stage04_context_after_is_null===true&&r.failed_second_object_installed===false,"Failed391 stage stays null and its object is excluded");
 same(r.prior_native_costs,{attempts:3,wall_seconds:201,cpu_seconds:152},"Input current conservative prior accounting");
 same(r.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Input unchanged native group caps");
 same(r.measured_current391_cost_lexemes,authority.measured_current_cost_lexemes,"Original measured decimal lexemes retained");
 req(r.charged_integers_are_measurements===false&&r.native_acceptance_claimed===false,"Conservative charges are not original measurements or admission");
 for(const key of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","historical_archive_endpoint_requests","provider_requests_by_native_component","native_processes_by_reader"])req(r[key]===0,"No duplicate accepted or historical action "+key);
}
const parentNative=nativeValues["accepted391-parent-validation.json"]||null;
const attempt=nativeValues["attempt-result.json"]||null,acceptance=nativeValues["critical-ancestry3-remaining2-acceptance.json"]||null;
const successState="ANCESTRY_REMAINING2_TWO_MODULES_FOUR_FULL_ENDPOINTS15_ACCEPTED";
const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;
if(attempt){
 const execution5=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]]));
 same(Object.fromEntries(Object.keys(execution5).map(k=>[k,attempt[k]])),execution5,"Current native attempt execution");
 req(attempt.schema==="p196-critical-ancestry3-remaining2-attempt-v1"&&attempt.retained_prefix_native_runs===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false,"Whole native attempt exact remaining-two boundaries");
 same(attempt.prior_native_costs,scope.prior_native_costs,"Whole native attempt exact prior debit");
 same(attempt.native_group_caps,scope.native_group_caps,"Whole native attempt unchanged caps");
 req(attemptMarker!==null,"Present native attempt has original marker");
 const am=attemptMarker.value;
 req(am.status===attempt.status&&am.stages===Object.keys(attempt.completed_stage_records).length&&am.retained_prefix_native_runs===0&&am.provider_requests_by_component===0,"Attempt marker matches original attempt");
 same(am.accepted_fresh_modules,Object.keys(attempt.accepted_fresh_modules).sort(),"Attempt marker complete accepted candidates");
 same(am.failure,attempt.failure,"Attempt marker exact failure");
}
const fullHostCandidate=e.terminal_outcome==="SUCCESS";
if(fullHostCandidate){
 req(source!==null&&hostFailure===null&&completeCustody&&c.whole_current391_verified===true&&c.exact_runtime_archive_verified===true,"Successful complete current391 custody");
 same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one current391 acquisition");
 req(nativeReady&&completeNative49&&parentNative!==null&&acceptance!==null&&attempt!==null,"Successful host requires complete49+2 original evidence");
 req(attempt.status===successState&&attempt.failure===null&&attempt.completed_prefix_requires_separate_root_and_peer_admission===false&&Object.keys(attempt.accepted_fresh_modules).length===2,"Successful whole remaining-two candidate");
 req(Object.keys(attempt.completed_stage_records).length===6&&empty(attempt.raw_export_errors),"Complete six stages and no native raw export error");
}


const bridge=nativeReady?{
 host_controller_record:FIXED.host_source,host_run_binding_record:norm(I.activation.record),original_job_log_record:logRecord,
 decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),
 host_source_review:norm(I.root_source_review.record).computed_git_blob,host_actual_output_review:null,
 source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:e.attempt,terminal_outcome:e.terminal_outcome,
 workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,os_defpath:I.os_defpath,runner_temp:I.runner_temp,
 component_binding_original:{record:currentBinding.record,body:currentBinding.body},
 host_input_validation_original:{record:inputOriginal.record,body:inputOriginal.body},
 current_carrier_expected:currentCarrier,materialization_paths:materialization,
 raw_file_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record]))
}:null;
return {
 schema:"p196-critical-ancestry-remaining2-current391-actual-host-review-v1",
 status:fullHostCandidate?"MATCHED_CURRENT_REMAINING2_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
 checks,execution:e,selected:FIXED,
 root_source_review_record:norm(I.root_source_review.record),fresh_clearance_record:norm(I.fresh_clearance.record),
 original_job_log_record:logRecord,original_log_acquisition_requests:I.original_log_acquisition_requests,
 terminal_jobs_record:norm(I.terminal_jobs.record),artifact_metadata_record:norm(I.artifacts_metadata_original.record),
 decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),
 source_marker:source,custody_marker:custody,host_failure_marker:hostFailure,native_attempt_marker:attemptMarker,
 native_raw_count:native.files.length,expected_success_native_raw_count:49,complete_native49:completeNative49,
 native_raw_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record])),
 separate_original_count:bindings.files.length,separate_original_records:Object.fromEntries(Object.entries(originalBindings).map(([n,r])=>[n,r.record])),
 complete_binding_input_export:completeBindingExport,separate_export_report:exportReport,separate_export_report_record:exportReportRecord,
 native_attempt_record:nativeFiles["attempt-result.json"]?.record||null,
 native_candidate_acceptance_record:nativeFiles["critical-ancestry3-remaining2-acceptance.json"]?.record||null,
 current_primary_artifact:primary?{id:primary.id,name:primary.name,bytes:primary.size_in_bytes,sha256:primary.digest.slice(7)}:null,
 current_complete_binding_record:c?norm(c.binding_record):null,complete_custody:completeCustody,
 whole_current391_verified:c?c.whole_current391_verified:false,exact_runtime_archive_verified:c?c.exact_runtime_archive_verified:false,
 accepted_context:scope.parent391.accepted_context,charged_prior_native_costs:scope.prior_native_costs,
 native_verifier_ready:nativeReady,native_input_bridge:bridge,
 current_output_archive_body_requests:0,current_output_archive_bodies_held:false,
 artifact_only_records:["artifact-bindings.json","receipts/host-result.json","complete archive and binary object payloads"],
 mathematical_admission:false,current_project_object_admission:false,canonical_replay_key:null,canonical_ledger_entries_added:0,
 actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0,
 qualification:"Only current host provenance and original transport are joined here. The native reader and independent admission review remain required. Original391 first-module context is retained, never rerun. No absent original body or measured counter is synthesized.",
 check_count:checks.length
};

}
