"use strict";
/* Original-evidence DATA only. No network, filesystem, native or project process. */
function verifyCase59Original(input,H,C) {
 const E=input.context,A=input.actual;
 const required=["head","run_id","job_id","attempt","workflow_id","original_log_binding","active_pins_binding","control_review_binding"];
 const missing=required.filter(k=>!A||A[k]===null||A[k]===undefined);
 for(const k of ["active_pins_text","control_review_text","control_review_commit","run_metadata","job_metadata","reference","decoder_source"])if(input[k]===null||input[k]===undefined)missing.push(k);
 if(missing.length||typeof input.original_log!=="string")return{schema:1,status:"BLOCKED_AWAITING_ROOT_ORIGINAL_EVIDENCE",missing:missing.concat(typeof input.original_log!=="string"?["original_log"]:[]),native_acceptance:false,original_endpoint_requests:0};
 const checks=[],ids=new Set(),same=(a,b)=>H.canon(a)===H.canon(b);
 function check(name,pass,detail){if(ids.has(name))throw Error("duplicate DATA check "+name);ids.add(name);const r={check:name,passed:!!pass};if(detail!==undefined)r.detail=detail;checks.push(r);return r.passed;}
 const fp=s=>H.fingerprint(s),safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.includes(":")&&!p.split("/").some(x=>x===""||x==="."||x==="..");
 const textPin=(name,s,p)=>check(name,typeof s==="string"&&p&&["bytes","sha256","git_blob_sha1"].every(k=>p[k]===undefined||fp(s)[k]===p[k]));
 const byteFiles={},projection={};
 const sourceText=input.reference[E.target.source_file],auditText=input.reference[E.target.audit_file];
 textPin("original.log_identity",input.original_log,A.original_log_binding);
 textPin("active.pins_identity",input.active_pins_text,A.active_pins_binding);
 textPin("control.genuine_whole_identity",input.control_review_text,A.control_review_binding);
 check("actual.Root_supplied_identity",/^[0-9a-f]{40}$/.test(A.head)&&[A.run_id,A.job_id,A.attempt,A.workflow_id].every(x=>Number.isSafeInteger(x)&&x>0));
 let decoded;
 try{decoded=C.decodeCompactProjection(input.original_log,H,E.compact_decoder.expected_projection);Object.assign(projection,decoded.receipt);for(const r of decoded.files)byteFiles[r.path]=C.compactBase64Decode(r.base64,r.bytes);}
 catch(error){return{schema:1,status:"REJECTED_OR_INCOMPLETE_COMPACT_TRANSPORT",error:String(error),checks,failed:checks.filter(x=>!x.passed),native_acceptance:false,original_endpoint_requests:0,original_log_binding:fp(input.original_log),full_original_archive_required_from_Root:true};}
 const fileMap=Object.fromEntries(decoded.files.map(r=>[r.path,r]));
 const read=p=>byteFiles[p]===undefined?null:C.compactUTF8(byteFiles[p]);
 const parse=p=>{const s=read(p);if(s===null)return null;try{return JSON.parse(s);}catch(e){check("JSON.parse:"+p,false,String(e));return null;}};
 const run=parse(E.paths.run)||{},exported=parse(E.paths.export_manifest)||{};
 const active=JSON.parse(input.active_pins_text),disabled=JSON.parse(input.reference["gate_pins.json"]),control=JSON.parse(input.control_review_text);
 const restored=JSON.parse(input.reference["accepted_imports.json"]),closure=JSON.parse(input.reference["EXACT_SOURCE_CLOSURE.json"]),sourceReview=JSON.parse(input.reference["diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"]);
 const actualRun=input.run_metadata||{},jobs=Array.isArray(input.job_metadata?.jobs)?input.job_metadata.jobs:[input.job_metadata],matchingJobs=jobs.filter(j=>j&&j.id===A.job_id),job=matchingJobs[0]||{};
 check("metadata.actual_run",actualRun.id===A.run_id&&actualRun.run_attempt===A.attempt&&actualRun.head_sha===A.head&&actualRun.workflow_id===A.workflow_id&&actualRun.head_branch===E.branch&&actualRun.status==="completed"&&actualRun.conclusion==="success");
 check("metadata.actual_job",matchingJobs.length===1&&job.run_id===A.run_id&&job.head_sha===A.head&&job.status==="completed"&&job.conclusion==="success");
 if(Object.hasOwn(job,"run_attempt"))check("metadata.job_attempt",job.run_attempt===A.attempt);
 check("metadata.original_log_acquisition_owned",A.original_log_binding.acquisition_owner==="root"&&A.original_log_binding.original_acquisitions===1);
 check("projection.all_nine_success",projection.file_count===9&&projection.missing_files.length===0&&projection.recorded_job_status==="success"&&projection.native_acceptance===false);
 check("projection.no_acceptance_credit",decoded.receipt.native_acceptance===false&&decoded.receipt.Lean_execution===0&&decoded.receipt.provider_requests===0);
 for(const p of E.compact_decoder.expected_projection.paths)check("projection.complete_member:"+p,!!fileMap[p]&&!!byteFiles[p]);
 if(!byteFiles[E.paths.run]||!byteFiles[E.paths.source]||!byteFiles[E.paths.audit]||!byteFiles[E.paths.object])return{schema:1,status:"REJECTED_MISSING_NATIVE_EVIDENCE",checks,failed:checks.filter(x=>!x.passed),projection,files:decoded.files,native_acceptance:false,original_endpoint_requests:0};
 const object=fileMap[E.paths.object],objectRel=E.target.module.replaceAll(".","/")+".olean",name=E.target.module,label=name.split(".").at(-1);
 const nativeRoot=String(run.lean_path||"").replace(/\/objects$/,""),runnerRoot=nativeRoot.replace(new RegExp("/"+E.stem+"-native$"),""),importRoot=runnerRoot+"/"+E.stem+"-native-imports/";
 check("native.canonical_work_roots",nativeRoot.startsWith("/")&&nativeRoot.endsWith("/"+E.stem+"-native")&&safe(nativeRoot.slice(1))&&run.lean_path===nativeRoot+"/objects"&&same(run.project_lean_roots,[nativeRoot+"/objects"]));

 const restoredFields=["schema","toolchain","new_scope","limits","closure","targets","runtime","source_authorities","native_task_fence","proposed_branch","proposed_workflow"];
 for(const k of restoredFields)check("active.unchanged:"+k,same(active[k],disabled[k]));
 const normalized=JSON.parse(JSON.stringify(active));normalized.enabled=disabled.enabled;normalized.activation_blockers=disabled.activation_blockers;normalized.control_review=disabled.control_review;normalized.files["INDEPENDENT_CONTROL_REVIEW.json"]=disabled.files["INDEPENDENT_CONTROL_REVIEW.json"];
 check("active.exact_permitted_finalization",same(normalized,disabled)&&active.enabled===true&&same(active.activation_blockers,[]));
 check("active.review_descriptor",same(active.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:active.files["INDEPENDENT_CONTROL_REVIEW.json"]})&&active.files["INDEPENDENT_CONTROL_REVIEW.json"]===fp(input.control_review_text).sha256);
 const req=JSON.parse(input.reference["CONTROL_REVIEW_REQUIREMENTS.json"]),immutable=Object.fromEntries(Object.entries(active.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"));
 check("control.current_scope_resources",control.schema===1&&control.status===req.required_status&&same(control.approved_scope,E.scope)&&same(control.approved_limits,E.limits));
 check("control.full_current_map",same(control.approved_immutable_input_sha256,immutable)&&same(control.approved_code_sha256,Object.fromEntries(req.code_files.map(k=>[k,active.files[k]])))&&control.approved_workflow_sha256===active.files["WORKFLOW.yml"]&&control.approved_input_handoff_sha256===active.files["ACCEPTED59_HANDOFF.json"]);
 check("control.Root_exact_binding",A.control_review_binding.sha256===active.files["INDEPENDENT_CONTROL_REVIEW.json"]&&A.control_review_binding.review_commit===input.control_review_commit);
 check("control.current_genuine_receipt",input.control_review_commit===E.authority.current_control_review.commit&&fp(input.control_review_text).sha256===E.authority.current_control_review.sha256&&fp(input.control_review_text).bytes===E.authority.current_control_review.bytes);
 for(const [path,pin]of Object.entries(E.reference_bindings))textPin("reference.whole_identity:"+path,input.reference[path],pin);
 check("decoder.genuine_fixed_component",E.compact_decoder.review==="35b8b267690f05310257dc3137651d62c3e276fb"&&fp(input.decoder_source).sha256===E.compact_decoder.codec_sha256);
 check("original.run_head_and_pins",run.source_commit===A.head&&run.pins_sha256===fp(input.active_pins_text).sha256);
 check("original.scope_and_status",run.schema==="p196-r64-eighteenth-case-declaration-progress-native-v1-receipt"&&run.status==="passed"&&same(run.scope,E.scope)&&run.native_processes_started===3&&run.native_launch_attempts===3);
 for(const k of ["old_source_compilations","old_replays","canonical_key_updates","version_probes"])check("original.zero:"+k,run[k]===0);
 check("original.no_canonical_activation",run.canonical_activation===false);
 check("original.unknown_runtime_fields_preserved",Object.hasOwn(run,"original_compiler_binary_sha256")&&run.original_compiler_binary_sha256===null&&Object.hasOwn(run,"original_full_std_inventory")&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true);
 check("export.original_schema_policy",exported.schema==="p196-r64-eighteenth-case-exclusion-evidence-export-v1"&&exported.job_status==="success"&&exported.old_import_roots_exported===false&&exported.provider_cache_exported===false&&exported.runtime_binary_archive_exported===false&&same(exported.allowed_new_objects,[E.paths.object]));
 const members=exported.members||{},omitted=exported.omitted_regular_files||[];
 for(const path of Object.keys(members))check("export.safe_member:"+path,safe(path)&&Number.isSafeInteger(members[path].bytes)&&members[path].bytes>=0&&/^[0-9a-f]{64}$/.test(members[path].sha256));
 for(const path of E.compact_decoder.expected_projection.paths)if(path!==E.paths.export_manifest)check("projection.original_manifest_join:"+path,!!fileMap[path]&&same(members[path],{bytes:fileMap[path].bytes,sha256:fileMap[path].sha256}));
 check("export.no_unbound_object",same(Object.keys(members).filter(x=>x.startsWith(E.prefix+"objects/")),[E.paths.object]));
 check("export.no_new_trace",!Object.hasOwn(members,E.paths.trace));
 const expectedOmitted=Object.keys(active.files).filter(x=>x.endsWith(".olean")).map(x=>E.bootstrap+x).sort();
 check("export.exact_historical_object_omissions",same(omitted.filter(x=>x.reason==="not_the_new_object").map(x=>x.path).sort(),expectedOmitted));
 check("export.only_defined_omissions",omitted.every(x=>safe(x.path)&&(x.reason==="not_the_new_object"&&expectedOmitted.includes(x.path)||x.reason==="python_cache"&&(/\.py[co]$/.test(x.path)||x.path.split("/").includes("__pycache__")))));
 const bootstrapMembers=Object.keys(members).filter(x=>x.startsWith(E.bootstrap)).map(x=>x.slice(E.bootstrap.length)).sort(),expectedBootstrap=Object.keys(active.files).filter(x=>!x.endsWith(".olean")).concat(["gate_pins.json"]).sort();
 check("export.complete_bootstrap_domain",same(bootstrapMembers,expectedBootstrap));
 for(const [path,sha]of Object.entries(active.files))if(!path.endsWith(".olean"))check("export.bootstrap_pin:"+path,members[E.bootstrap+path]?.sha256===sha);
 check("export.actual_active_pins",same(members[E.bootstrap+"gate_pins.json"],{bytes:fp(input.active_pins_text).bytes,sha256:fp(input.active_pins_text).sha256}));
 check("export.actual_current_review",same(members[E.bootstrap+"INDEPENDENT_CONTROL_REVIEW.json"],{bytes:fp(input.control_review_text).bytes,sha256:fp(input.control_review_text).sha256}));
 check("imports.exact_59_snapshot",restored.imports.length===59&&run.accepted_import_count===59&&same(run.accepted_import_snapshot,E.expected_snapshot));
 const expectedLinks=Object.fromEntries(Object.entries(E.expected_snapshot).map(([path,sha])=>[path,{target:importRoot+path,object_sha256:sha}]));
 check("imports.exact_59_links",same(run.accepted_import_links,expectedLinks));
 check("imports.same_original_authority",same(run.original_acceptance_authority,restored.authority));
 check("imports.exact_source_graph",same(run.source_graph,E.expected_graph)&&same(closure.graph,E.expected_graph)&&Object.keys(run.source_graph||{}).length===60);
 for(const row of restored.imports){const rel=row.module.replaceAll(".","/"),sourcePath=E.prefix+"evidence/imports/"+rel+".lean";check("imports.exported_source_identity:"+row.module,same(members[sourcePath],{bytes:row.source.bytes,sha256:row.source.sha256}));check("imports.bound_object_identity:"+row.module,run.accepted_import_snapshot?.[rel+".olean"]===row.object.sha256&&run.accepted_import_links?.[rel+".olean"]?.object_sha256===row.object.sha256);}
 check("imports.intake_digest_join",/^[0-9a-f]{64}$/.test(run.intake_sha256||"")&&members[E.prefix+"evidence/imports/intake.json"]?.sha256===run.intake_sha256);

 const parents=["runtime/checker","runtime/system-libraries","runtime/system-libraries/usr","runtime/system-libraries/usr/lib","runtime/system-libraries/usr/lib/x86_64-linux-gnu","runtime/toolchain"];
 const expectedRuntime={status:"passed",manifest_sha256:E.runtime_manifest_identity.sha256,declared_records:5145,actual_entries:5151,declared_regular_files:4672,hydrator_parent_directories:Object.fromEntries(parents.map(path=>[path,{path,type:"directory",mode:493}])),expected_records_sha256:E.runtime_records_sha256,actual_records_sha256:E.runtime_records_sha256,missing:[],extra:[],changed:[],provenance_fields:"Original source/source_target retained from the exact pinned manifest."};
 const runtimeManifest=JSON.parse(input.reference["runtime_manifest.json"]),runtimeRecords=Object.fromEntries(runtimeManifest.files.map(r=>[r.path,r]));
 check("runtime.pinned_full_manifest",fp(input.reference["runtime_manifest.json"]).sha256===E.runtime_manifest_identity.sha256&&runtimeManifest.files.length===5145&&H.sha256bytes(H.utf8(H.canon(runtimeRecords)))===E.runtime_records_sha256);
 const runtimeFields={file:["bytes","mode","path","sha256","source","type"],directory:["mode","path","source","type"],symlink:["path","source","source_target","target","type"]};
 for(const r of runtimeManifest.files)check("runtime.exact_declared_fields:"+r.path,same(Object.keys(r).sort(),runtimeFields[r.type])&&safe(r.path)&&r.path.startsWith("runtime/")&&typeof r.source==="string"&&r.source.startsWith("/")&&(r.type==="symlink"?!Object.hasOwn(r,"mode")&&typeof r.target==="string"&&typeof r.source_target==="string":[420,493].includes(r.mode)));
 check("runtime.exact_12_absent_modes",same(runtimeManifest.files.filter(r=>r.type==="symlink"&&!Object.hasOwn(r,"mode")).map(r=>r.path),E.runtime_symlink_mode_absence_paths)&&E.runtime_symlink_mode_absence_paths.length===12);
 check("runtime.original_before_native",same(run.runtime_inventory_before_native,expectedRuntime));
 check("runtime.original_pins_unchanged",same(run.runtime,E.runtime));
 check("runtime.exported_manifest_hash",same(members["runtime-evidence/runtime_manifest.json"],{bytes:E.runtime_manifest_identity.bytes,sha256:E.runtime_manifest_identity.sha256}));
 check("source.complete_original_bytes",read(E.paths.source)===sourceText&&fileMap[E.paths.source].bytes===E.target.source_bytes&&fileMap[E.paths.source].sha256===E.target.source_sha256);
 check("audit.complete_original_bytes",read(E.paths.audit)===auditText&&fileMap[E.paths.audit].bytes===E.target.audit_bytes&&fileMap[E.paths.audit].sha256===E.target.audit_sha256);
 const shortEndpoint=E.endpoint.endpoint.split(".").at(-1),marker="theorem "+shortEndpoint;
 const sourceType=sourceText.split(marker)[1]?.split(" := by")[0],auditType=auditText.split("\nexample")[1]?.split(" :=")[0];
 check("fulltype.source_literal_exact",sourceType===E.endpoint.literal_type&&sourceReview.complete_source_type===sourceType&&sourceReview.full_type===sourceType&&fp(sourceType||"").sha256===E.endpoint.literal_type_sha256);
 check("fulltype.imported_audit_literal_exact",auditType===E.endpoint.audit_literal_type&&sourceReview.complete_literal_audit_type===auditType&&sourceReview.full_literal_type===auditType&&fp(auditType||"").sha256===E.endpoint.audit_literal_type_sha256);
 check("fulltype.original17_14_five",E.endpoint.explicit_arguments===17&&E.endpoint.proof_premises===14&&E.endpoint.conclusion_implications===5&&same(E.endpoint.additional_public_premises,[])&&sourceReview.original_binders===17&&sourceReview.original_premises===14&&sourceReview.original_conclusion_implications===5&&sourceType?.startsWith(E.endpoint.public_telescope)&&auditType?.startsWith(E.endpoint.public_telescope)&&sourceReview.public_telescope===E.endpoint.public_telescope);
 check("fulltype.original_explicit_audit_application",auditText.includes(E.endpoint.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));

 const stages=Array.isArray(run.stages)?run.stages:[],objectMap={[objectRel]:object.sha256};
 check("native.exact_stage_order",same(stages.map(r=>[r.module,r.stage]),E.stage_order.map(s=>[name,s])));
 const axiomsByStage={},stagePins=[];
 const childLimits={observed_child_limits:{cpu_seconds:[E.limits.cpu_seconds,E.limits.cpu_seconds],cpus:E.limits.cpus,memory_bytes:[E.limits.memory_bytes,E.limits.memory_bytes],stack_bytes:[E.limits.stack_bytes,E.limits.stack_bytes]},parent_wall_timeout_seconds:E.limits.wall_seconds,schema:"p196-case59-declaration-progress-child-limits-v1"};
 const childLimitsLine="P196_CASE59_NATIVE_LIMITS "+H.canon(childLimits)+"\n";
 const expectedMarkers=[...sourceText.matchAll(/^  h\.putStr "(P196_CASE59_DECLARATION_PROGRESS [^"\n]+)\\n"$/gm)].map(m=>m[1]+"\n");
 check("native.diagnostic_300_second_scope",E.limits.cpu_seconds===300&&E.limits.wall_seconds===300);
 check("native.fixed50_source_markers",expectedMarkers.length===50&&new Set(expectedMarkers).size===50&&expectedMarkers.slice(0,49).every((x,i)=>x.startsWith("P196_CASE59_DECLARATION_PROGRESS BEGIN "+String(i+1).padStart(2,"0")+" "))&&expectedMarkers[49]==="P196_CASE59_DECLARATION_PROGRESS DECLARATIONS_COMPLETE 49\n");
 const markerPrefix=expectedMarkers.join("");
 const escape=s=>s.replace(/[.*+?^$(){}|[\]\\]/g,"\\$&");
 function axiomList(text){const pattern=new RegExp("^'"+escape(E.endpoint.endpoint)+"' (?:depends on axioms:\\s*\\[([^\\]]*)\\]|does not depend on any axioms)\\s*$"),m=text.match(pattern);if(!m)return null;return(m[1]||"").split(",").map(x=>x.trim()).filter(Boolean);}
 for(let i=0;i<3;i++){
  const stage=E.stage_order[i],s=stages[i]||{},logPath=E.prefix+"evidence/"+label+"."+stage+".log",log=read(logPath);
  const command=stage==="official_replay"?[E.checker,name]:stage==="imported_audit"?[E.compiler,...E.flags,"Audits/"+label+".lean"]:[E.compiler,...E.flags,"-o",nativeRoot+"/objects/"+objectRel,name.replaceAll(".","/")+".lean"];
  check("native.command_cwd_status:"+stage,s.module===name&&s.stage===stage&&same(s.command,command)&&s.cwd===nativeRoot+"/lean"&&s.status==="passed"&&s.returncode===0&&Number.isFinite(s.seconds)&&s.seconds>=0&&s.seconds<=E.limits.wall_seconds&&s.timeout!==true&&!Object.hasOwn(s,"launch_error"));
  check("native.whole_log_identity:"+stage,log!==null&&s.log===logPath.split("/").at(-1)&&s.log_sha256===fileMap[logPath]?.sha256);
  let proofLog=log;
  const limitsExact=proofLog!==null&&proofLog.startsWith(childLimitsLine)&&proofLog.indexOf("P196_CASE59_NATIVE_LIMITS ",childLimitsLine.length)===-1;
  check("native.exact_measured_child_limits:"+stage,limitsExact);
  if(limitsExact)proofLog=proofLog.slice(childLimitsLine.length);
  if(stage==="compile"){
   const markersExact=proofLog!==null&&proofLog.startsWith(markerPrefix)&&expectedMarkers.length===50;
   check("native.complete_ordered_declaration_progress",markersExact);
   if(markersExact)proofLog=proofLog.slice(markerPrefix.length);
  }
  if(stage==="official_replay")check("native.same_object_replay_no_output",proofLog==="");
  else{const a=proofLog===null?null:axiomList(proofLog);axiomsByStage[stage]=a;check("native.full_single_endpoint_axioms:"+stage,a!==null&&new Set(a).size===a.length&&a.every(x=>E.allowed_axioms.includes(x))&&!log.includes("sorryAx"));}
  const pc=s.postcheck||{};
  check("native.same_new_and59_restored:"+stage,pc.status==="passed"&&pc.accepted_import_count===59&&pc.actual_link_count===59&&same(pc.new_object_hashes,objectMap)&&same(pc.failures,[])&&same(pc.mode_failures,[])&&same(pc.restored_objects,{status:"passed",count:59}));
  check("runtime.after_stage:"+stage,same(pc.runtime,expectedRuntime));
  if(fileMap[logPath])stagePins.push({stage,seconds:s.seconds,command:s.command,cwd:s.cwd,log_identity:Object.fromEntries(Object.entries(fileMap[logPath]).filter(([k])=>k!=="base64"))});
 }
 check("native.same_compile_imported_axioms",same(axiomsByStage.compile,axiomsByStage.imported_audit)&&Array.isArray(axiomsByStage.compile));
 const exactTarget={module:name,status:"passed",source_sha256:E.target.source_sha256,audit_sha256:E.target.audit_sha256,object_sha256:object.sha256,trace_sha256:null,canonical_replay_key:null,endpoint_axioms:{[E.endpoint.endpoint]:axiomsByStage.imported_audit}};
 check("native.exact_one_passed_target",same(run.targets,[exactTarget]));
 check("native.trace_key_explicit_null",Array.isArray(run.targets)&&run.targets.length===1&&Object.hasOwn(run.targets[0],"trace_sha256")&&run.targets[0].trace_sha256===null&&Object.hasOwn(run.targets[0],"canonical_replay_key")&&run.targets[0].canonical_replay_key===null);
 check("native.final_postcheck_exact",same(run.latest_postcheck,stages[2]?.postcheck)&&same(run.latest_postcheck?.new_object_hashes,objectMap));
 for(const [path,row]of Object.entries(fileMap))check("modes.projected_regular_exact:"+path,(row.original_zip_mode_raw&61440)===32768&&row.original_zip_mode===(row.original_zip_mode_raw&4095)&&row.original_permission_mode===row.original_zip_mode);
 const bootstrapLog=read(E.paths.bootstrap_log)||"",bootstrapRows=[];
 for(const line of bootstrapLog.split("\n")){if(line.trimStart().startsWith("{")){try{bootstrapRows.push(JSON.parse(line));}catch(error){check("bootstrap.JSON_receipt:"+bootstrapRows.length,false,String(error));}}}
 check("bootstrap.exact_no_native_preflight",bootstrapRows.some(r=>r.status==="preflight_passed"&&same(r.scope,E.scope)&&r.native_processes_started===0));
 for(let i=0;i<bootstrapRows.length;i++){const r=bootstrapRows[i];if(Object.hasOwn(r,"native_processes_started"))check("bootstrap.no_native:"+i,r.native_processes_started===0);if(Object.hasOwn(r,"new_provider_requests"))check("bootstrap.no_new_provider:"+i,r.new_provider_requests===0);if(Object.hasOwn(r,"status"))check("bootstrap.no_failed_receipt:"+i,["passed","preflight_passed"].includes(r.status));}
 check("actual.first_attempt_only",A.attempt===1&&actualRun.event==="push");
 const failed=checks.filter(r=>!r.passed);
 return {schema:1,status:failed.length?"REJECTED_OR_INCOMPLETE_CASE59_ORIGINAL_DATA":"PASS_CASE59_ORIGINAL_DATA_FOR_ROOT_ADMISSION_REVIEW",candidate:E.candidate,actual:{head:A.head,run_id:A.run_id,job_id:A.job_id,attempt:A.attempt,workflow_id:A.workflow_id},check_count:checks.length,failed,checks,scope:E.scope,projection,stages:stagePins,new_object:Object.fromEntries(Object.entries(object).filter(([k])=>k!=="base64")),full_source_type:E.endpoint.literal_type,full_literal_audit_type:E.endpoint.audit_literal_type,public_telescope:E.endpoint.public_telescope,original_binders:17,original_premises:14,conclusion_implications:5,trace:null,canonical_replay_key:null,source_graph:E.expected_graph,qualifications:E.qualifications,bootstrap_receipts:bootstrapRows,decoded_files:decoded.files,native_acceptance:false,original_endpoint_requests:0,project_processes_executed:0,archive_full_inflation_claimed:false};
}
