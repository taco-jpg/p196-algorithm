"use strict";
/* Pure DATA assessment of one already-captured timeout. No native, network, project helper, or success-only verifier. */
function verifyCase59TimeoutEvidence(files,H,C) {
 const j=p=>JSON.parse(files[p]),fp=H.fingerprint,same=(a,b)=>H.canon(a)===H.canon(b);
 const checks=[],names=new Set();
 const ck=(check,passed,detail)=>{if(names.has(check))throw Error("duplicate check: "+check);names.add(check);const r={check,passed:!!passed};if(detail!==undefined)r.detail=detail;checks.push(r);return r.passed;};
 const pin=(name,text,p)=>ck(name,typeof text==="string"&&p&&["bytes","sha256","git_blob_sha1"].every(k=>p[k]===undefined||fp(text)[k]===p[k]));
 const safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>x===""||x==="."||x==="..");
 const E=j("CONTEXT.json"),A=j("ACTUAL_INPUT_BINDINGS.json"),G=j("ACTUAL_GIT_BINDINGS.json");
 const D=j("INDEPENDENT_DECODER_RECEIPT.json"),rootD=j("custody/COMPACT_PROJECTION_RECEIPT.json");
 const read=p=>files["custody/original/"+p];
 const run=JSON.parse(read(E.paths.run)),exported=JSON.parse(read(E.paths.export_manifest)),members=exported.members;
 const active=j("reference/active_gate_pins.json"),disabled=j("reference/disabled_gate_pins.json");
 const control=j("reference/INDEPENDENT_CONTROL_REVIEW.json"),sourceReview=j("reference/INDEPENDENT_SOURCE_REVIEW.json");
 const imports=j("reference/accepted_imports.json"),closure=j("reference/EXACT_SOURCE_CLOSURE.json"),requirements=j("reference/CONTROL_REVIEW_REQUIREMENTS.json");
 const terminal=j("custody/TERMINAL_RUN.json"),jobList=j("custody/TERMINAL_JOBS.json"),ledger=j("custody/ORIGINAL_REQUEST_LEDGER.json");
 const jobs=jobList.jobs.filter(x=>x.id===A.job_id),job=jobs[0]||{},artifacts=j("custody/ARTIFACT_METADATA.json").artifacts;
 const short=E.target.module.split(".").at(-1),compilePath=E.prefix+"evidence/"+short+".compile.log";
 const replayPath=E.prefix+"evidence/"+short+".official_replay.log",auditLogPath=E.prefix+"evidence/"+short+".imported_audit.log";
 const originalLog=files["original/CASE59_ORIGINAL_LOG.txt"];
 ck("phase.actual_terminal_failure_inputs",A.status==="ACTUAL_TERMINAL_FAILURE_INPUTS"&&A.native_acceptance===false);
 ck("phase.preparation_actual_fields_remain_historical",Object.values(E.actual).every(x=>x===null));
 pin("log.whole_identity",originalLog,A.original_log);
 ck("log.exact_known_original_identity",fp(originalLog).bytes===351156&&fp(originalLog).sha256==="4754ee536361b557d3e6b1b3903c07646cbe216eef95c5b1c99dc1be912a3bf9"&&fp(originalLog).git_blob_sha1==="c08c1c4da82be87885b7a062da3bc2d0f1cb364f");
 ck("decoder.fixed_reviewed_component",fp(files["COMPACT_PROJECTION_CODEC.js"]).sha256===E.compact_decoder.codec_sha256&&E.compact_decoder.codec_sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf"&&E.compact_decoder.review==="35b8b267690f05310257dc3137651d62c3e276fb");
 ck("decoder.exact_helper_identity",fp(files["HASH_HELPERS.js"]).sha256==="47ea4d8503dd65e355977859a6d6c9a55151f4778d6da3f4434aa32959195960");
 ck("decoder.independent_once_receipt_equals_Root",same(D,rootD));
 ck("decoder.failure_subset_counts",D.status==="PASS_COMPLETE_COMPACT_ORIGINAL_PROJECTION_DATA"&&D.projection_schema==="p196-evidence-gzip-base64-v1"&&D.recorded_job_status==="failure"&&D.file_count===6&&D.chunk_count===13&&D.raw_bytes===1245271&&D.compressed_bytes===216007&&D.echoes===4);
 ck("decoder.bounded_original_subset",D.raw_bytes<=16777216&&D.compressed_bytes<=4194304&&D.native_acceptance===false&&D.Lean_execution===0&&D.provider_requests===0);
 const missing=[replayPath,auditLogPath,E.paths.object].sort(),present=D.files.map(r=>r.path).sort();
 ck("decoder.exact_three_absent_members",same(D.missing_files.map(r=>r.path).sort(),missing)&&D.missing_files.every(r=>r.reason==="absent_from_preserved_original"));
 ck("decoder.complete_expected_nine_partition",same(present.concat(missing).sort(),E.compact_decoder.expected_projection.paths.slice().sort())&&new Set(present.concat(missing)).size===9);
 ck("decoder.reported_only_inner_identity",D.original_inner_archive.bytes===70351249&&D.original_inner_archive.sha256==="97086e3a19bd7b6c5d8db5c4bb6b0869e43708f69a79577d6bb5f67fccaae92b");
 const rootRows=j("custody/ORIGINAL_MEMBER_BINDINGS.json");
 for(const r of D.files){
  const text=read(r.path),p=fp(text);
  ck("member.whole_hash:"+r.path,safe(r.path)&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1);
  ck("member.CRC_and_modes:"+r.path,C.compactCRC32(H.utf8(text)).toString(16).padStart(8,"0")===r.crc32&&r.original_zip_mode===420&&r.original_zip_mode_raw===33188&&r.original_permission_mode===420);
  if(r.path!==E.paths.export_manifest)ck("member.export_join:"+r.path,members[r.path]?.bytes===r.bytes&&members[r.path]?.sha256===r.sha256);
 }
 ck("metadata.exact_actual_identity",A.head==="d115e80eb59ea19bcaf54b9acd0de6490143a257"&&A.run_id===52072942298&&A.job_id===161011695880&&A.attempt===1&&A.workflow_id===470011819);
 ck("metadata.terminal_run",terminal.id===A.run_id&&terminal.head_sha===A.head&&terminal.run_attempt===A.attempt&&terminal.workflow_id===A.workflow_id&&terminal.head_branch===E.branch&&terminal.event==="push"&&terminal.status==="completed"&&terminal.conclusion==="failure");
 ck("metadata.terminal_job",jobs.length===1&&job.run_id===A.run_id&&job.head_sha===A.head&&job.run_attempt===A.attempt&&job.head_branch===E.branch&&job.status==="completed"&&job.conclusion==="failure");
 ck("metadata.only_native_step_failed",same(job.steps.filter(s=>s.conclusion==="failure").map(s=>s.number),[5]));
 for(const n of [3,4,6,7])ck("metadata.bootstrap_runtime_preservation_upload:"+n,job.steps.some(s=>s.number===n&&s.status==="completed"&&s.conclusion==="success"));
 ck("ledger.Root_original_ownership",ledger.owner==="Root64"&&ledger.head===A.head&&ledger.run===A.run_id&&ledger.job===A.job_id&&ledger.attempt===1&&ledger.workflow_id===A.workflow_id&&ledger.branch_creation_count===1);
 ck("ledger.LOG1_closed_ART0",ledger.LOG.requests===1&&ledger.LOG.reservations===0&&ledger.LOG.status==="CLOSED_COMPLETE_RESPONSE"&&same(ledger.LOG.binding,fp(originalLog))&&ledger.ART.requests===0&&ledger.ART.status==="UNREQUESTED"&&ledger.native_acceptance===null);
 ck("ledger.reported_artifact_metadata_only",artifacts.length===1&&artifacts[0].id===17962037437&&artifacts[0].size_in_bytes===68826500&&artifacts[0].workflow_run.head_sha===A.head&&artifacts[0].workflow_run.id===A.run_id&&ledger.ART.metadata_digest===artifacts[0].digest);
 const wrapper=j("custody/POSTDECODE_WRAPPER_OBSERVATION.json");
 ck("history.Root_secondary_wrapper_correction",wrapper.exception==="Error: base64 length"&&wrapper.decoder_changed===false&&wrapper.original_requests_repeated===0&&wrapper.corrected_all_six_text_bindings===true&&wrapper.correction.includes("maxBytes"));
 pin("active.whole_pins",files["reference/active_gate_pins.json"],A.active_pins);
 pin("authority.whole_genuine_control",files["reference/INDEPENDENT_CONTROL_REVIEW.json"],A.genuine_control_review);
 const normalized=JSON.parse(JSON.stringify(active));normalized.enabled=disabled.enabled;normalized.activation_blockers=disabled.activation_blockers;normalized.control_review=disabled.control_review;normalized.files["INDEPENDENT_CONTROL_REVIEW.json"]=disabled.files["INDEPENDENT_CONTROL_REVIEW.json"];
 ck("active.exact_reviewed_finalization",same(normalized,disabled)&&active.enabled===true&&same(active.activation_blockers,[]));
 ck("active.current_control_binding",A.control_review_commit===E.authority.current_control_review.commit&&A.control_review_commit==="c321ccebab63efcba54c352ef7743e0c1127a60f"&&active.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&active.control_review.sha256===fp(files["reference/INDEPENDENT_CONTROL_REVIEW.json"]).sha256);
 ck("control.current_scope_limits",control.schema===1&&control.status===requirements.required_status&&same(control.approved_scope,E.scope)&&same(control.approved_limits,E.limits));
 ck("control.current_full_map_and_code",same(control.approved_immutable_input_sha256,Object.fromEntries(Object.entries(active.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json")))&&same(control.approved_code_sha256,Object.fromEntries(requirements.code_files.map(p=>[p,active.files[p]])))&&requirements.code_files.length===10);
 ck("control.fixed_resources",same(E.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 ck("control.full_endpoint_and_closure",same(active.targets,[E.target])&&same(active.new_scope,E.scope)&&same(run.source_graph,E.expected_graph)&&same(closure.graph,E.expected_graph));
 const referenceMap={"gate_pins.json":"disabled_gate_pins.json","case_review/INDEPENDENT_SOURCE_REVIEW.json":"INDEPENDENT_SOURCE_REVIEW.json"};
 for(const [path,p]of Object.entries(E.reference_bindings)){
  const name=referenceMap[path]||path;
  if(path===E.target.source_file)pin("reference.source_identity",read(E.paths.source),p);
  else if(path===E.target.audit_file)pin("reference.audit_identity",read(E.paths.audit),p);
  else pin("reference.whole_identity:"+path,files["reference/"+name],p);
 }

 const source=read(E.paths.source),audit=read(E.paths.audit);
 const sourceType=source.split("theorem "+E.endpoint.endpoint.split(".").at(-1))[1]?.split(" := by")[0];
 const auditType=audit.split("\nexample")[1]?.split(" :=")[0];
 ck("source.exact_current_bytes",fp(source).bytes===96184&&fp(source).sha256===E.target.source_sha256&&fp(audit).bytes===13914&&fp(audit).sha256===E.target.audit_sha256);
 ck("source.genuine_source_only_authority",sourceReview.schema===1&&sourceReview.status==="PASS_UNCOMPILED"&&sourceReview.candidate_commit==="47a745402c0fea72bf5bfaea94250811aace412b"&&sourceReview.compiled===false&&sourceReview.native_acceptance===null&&sourceReview.new_object===null);
 ck("types.complete_source_literal",sourceType===E.endpoint.literal_type&&sourceType===sourceReview.complete_source_type&&sourceType===sourceReview.full_type&&fp(sourceType||"").sha256===E.endpoint.literal_type_sha256);
 ck("types.complete_imported_audit_literal",auditType===E.endpoint.audit_literal_type&&auditType===sourceReview.complete_literal_audit_type&&auditType===sourceReview.full_literal_type&&fp(auditType||"").sha256===E.endpoint.audit_literal_type_sha256);
 ck("types.original_17_14_five_unchanged",E.endpoint.explicit_arguments===17&&E.endpoint.proof_premises===14&&E.endpoint.conclusion_implications===5&&same(E.endpoint.additional_public_premises,[])&&sourceReview.original_binders===17&&sourceReview.original_premises===14&&sourceReview.original_conclusion_implications===5&&sourceType.startsWith(E.endpoint.public_telescope)&&auditType.startsWith(E.endpoint.public_telescope)&&sourceReview.public_telescope===E.endpoint.public_telescope);
 ck("types.exact_full_audit_application",audit.includes(E.endpoint.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 ck("types.no_audit_execution_or_axiom_claim",!Object.hasOwn(members,auditLogPath)&&run.targets.length===0);
 ck("run.actual_head_and_pins",run.source_commit===A.head&&run.pins_sha256===fp(files["reference/active_gate_pins.json"]).sha256);
 ck("run.actual_failed_scope",run.schema==="p196-r64-eighteenth-case-exclusion-native-v1-receipt"&&run.status==="failed"&&same(run.scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
 ck("run.one_attempt_one_process",run.native_processes_started===1&&run.native_launch_attempts===1&&run.stages.length===1);
 ck("run.no_target_or_new_object",same(run.targets,[])&&same(run.latest_postcheck.new_object_hashes,{})&&same(run.failure_postcheck.new_object_hashes,{}));
 for(const k of ["old_source_compilations","old_replays","canonical_key_updates","version_probes"])ck("run.zero:"+k,run[k]===0);
 ck("run.no_canonical_activation",run.canonical_activation===false);
 ck("run.unknown_runtime_fields_preserved",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true);
 const stage=run.stages[0],nativeRoot="/home/runner/work/_temp/"+E.stem+"-native",importRoot=nativeRoot+"-imports/";
 const sourceRel=E.target.module.replaceAll(".","/")+".lean",objectRel=E.target.module.replaceAll(".","/")+".olean";
 const command=[E.compiler,...E.flags,"-o",nativeRoot+"/objects/"+objectRel,sourceRel];
 ck("native.exact_compile_command",stage.module===E.target.module&&stage.stage==="compile"&&same(stage.command,command));
 ck("native.exact_work_roots",stage.cwd===nativeRoot+"/lean"&&run.lean_path===nativeRoot+"/objects"&&same(run.project_lean_roots,[nativeRoot+"/objects"]));
 ck("native.actual_timeout_exit",stage.status==="failed"&&stage.returncode===124&&stage.timeout===true&&stage.seconds===1200.0193989709999&&stage.seconds>=E.limits.wall_seconds&&stage.seconds<E.limits.wall_seconds+1);
 ck("native.empty_log_no_declaration_locator",stage.log===short+".compile.log"&&read(compilePath)===""&&stage.log_sha256===fp("").sha256);
 ck("native.exact_failure_marker",run.failure==="Actual stage failure: "+short+".compile");
 ck("native.replay_audit_object_absent",missing.every(p=>!Object.hasOwn(members,p)&&read(p)===undefined));
 ck("native.trace_absent_no_new_replay_key",!Object.hasOwn(members,E.paths.trace)&&run.targets.length===0&&run.canonical_key_updates===0);
 const bootstrap=JSON.parse(read(E.paths.bootstrap_log));
 ck("bootstrap.passed_without_native",bootstrap.status==="preflight_passed"&&same(bootstrap.scope,E.scope)&&bootstrap.native_processes_started===0);
 ck("imports.exact_snapshot",same(run.accepted_import_snapshot,E.expected_snapshot)&&Object.keys(run.accepted_import_snapshot).length===59&&run.accepted_import_count===59);
 ck("imports.exact_provider_manifest",fp(files["reference/accepted_imports.json"]).sha256===E.accepted_imports_sha256&&imports.imports.length===59&&new Set(imports.imports.map(x=>x.module)).size===59);
 ck("imports.exact_link_domain",same(Object.keys(run.accepted_import_links).sort(),Object.keys(E.expected_snapshot).sort()));
 for(const row of imports.imports){
  const rel=row.module.replaceAll(".","/"),obj=rel+".olean",link=run.accepted_import_links[obj];
  ck("imports.object_and_link:"+row.module,run.accepted_import_snapshot[obj]===row.object.sha256&&E.expected_snapshot[obj]===row.object.sha256&&link.object_sha256===row.object.sha256&&link.target===importRoot+obj);
  const path=E.prefix+"evidence/imports/"+rel+".lean";
  ck("imports.export_source_binding:"+row.module,members[path]?.bytes===row.source.bytes&&members[path]?.sha256===row.source.sha256);
 }
 ck("imports.intake_hash_join",members[E.prefix+"evidence/imports/intake.json"]?.sha256===run.intake_sha256&&run.intake_sha256==="ba55098b841cf599518a08b172c1de983983c32db86e9b50c04f6cb752368c5b");
 const expectedPost={status:"passed",accepted_import_count:59,actual_link_count:59,new_object_hashes:{},failures:[]};
 ck("guards.failure_object_links",same(run.failure_postcheck,expectedPost));
 ck("guards.restored_modes",same(run.failure_import_modes,{status:"passed"})&&same(stage.postcheck.mode_failures,[])&&same(run.latest_postcheck.mode_failures,[]));
 for(const [tag,p]of [["stage",stage.postcheck],["latest",run.latest_postcheck]]){
  ck("guards."+tag+"_old59_unchanged",Object.entries(expectedPost).every(([k,v])=>same(p[k],v))&&same(p.restored_objects,{status:"passed",count:59}));
 }
 const runtimeManifest=j("reference/runtime_manifest.json"),runtimeRows=runtimeManifest.files,records=Object.fromEntries(runtimeRows.map(r=>[r.path,r]));
 ck("runtime.exact_full_manifest_and_records",fp(files["reference/runtime_manifest.json"]).sha256===E.runtime_manifest_identity.sha256&&runtimeRows.length===5145&&H.sha256bytes(H.utf8(H.canon(records)))===E.runtime_records_sha256);
 const fields={file:["bytes","mode","path","sha256","source","type"],directory:["mode","path","source","type"],symlink:["path","source","source_target","target","type"]};
 const modeProblems=runtimeRows.filter(r=>!same(Object.keys(r).sort(),fields[r.type])||!safe(r.path)||!r.path.startsWith("runtime/")||typeof r.source!=="string"||!r.source.startsWith("/")||(r.type==="symlink"?(Object.hasOwn(r,"mode")||typeof r.target!=="string"||typeof r.source_target!=="string"):![420,493].includes(r.mode))).map(r=>r.path);
 ck("runtime.aggregate_exact_5145_field_domains",modeProblems.length===0,{records:5145,mismatches:modeProblems});
 ck("runtime.exact_12_absent_symlink_modes",same(runtimeRows.filter(r=>r.type==="symlink"&&!Object.hasOwn(r,"mode")).map(r=>r.path).sort(),E.runtime_symlink_mode_absence_paths.slice().sort())&&E.runtime_symlink_mode_absence_paths.length===12);
 ck("runtime.file_directory_counts",runtimeRows.filter(r=>r.type==="file").length===4672&&runtimeRows.filter(r=>r.type==="directory").length===461);
 const parents=["runtime/checker","runtime/system-libraries","runtime/system-libraries/usr","runtime/system-libraries/usr/lib","runtime/system-libraries/usr/lib/x86_64-linux-gnu","runtime/toolchain"];
 const runtimeExpected={status:"passed",manifest_sha256:E.runtime_manifest_identity.sha256,declared_records:5145,actual_entries:5151,declared_regular_files:4672,hydrator_parent_directories:Object.fromEntries(parents.map(path=>[path,{path,type:"directory",mode:493}])),expected_records_sha256:E.runtime_records_sha256,actual_records_sha256:E.runtime_records_sha256,missing:[],extra:[],changed:[],provenance_fields:"Original source/source_target retained from the exact pinned manifest."};
 ck("runtime.exact_frozen_configuration",same(run.runtime,E.runtime));
 for(const [tag,v]of [["before",run.runtime_inventory_before_native],["stage",stage.postcheck.runtime],["latest",run.latest_postcheck.runtime],["failure",run.failure_runtime_postcheck]])ck("runtime.actual_5151_guard:"+tag,same(v,runtimeExpected));
 const graph=run.source_graph,nodes=Object.keys(graph),projectEdges=nodes.reduce((n,k)=>n+graph[k].filter(d=>Object.hasOwn(graph,d)).length,0),stdEdges=nodes.reduce((n,k)=>n+graph[k].filter(d=>d==="Std").length,0),reachable=new Set();
 const visit=n=>{if(reachable.has(n))return;reachable.add(n);for(const d of graph[n]||[])if(Object.hasOwn(graph,d))visit(d);};visit(E.target.module);
 ck("graph.exact_60_97_5_reachable",nodes.length===60&&projectEdges===97&&stdEdges===5&&reachable.size===60&&nodes.every(n=>reachable.has(n))&&nodes.every(n=>graph[n].every(d=>Object.hasOwn(graph,d)||d==="Std")));
 ck("graph.original59_plus_only_case",same(nodes.filter(n=>n!==E.target.module).sort(),imports.imports.map(r=>r.module).sort())&&same(graph[E.target.module],E.target.source_imports));

 ck("export.actual_failed_policy",exported.schema==="p196-r64-eighteenth-case-exclusion-evidence-export-v1"&&exported.job_status==="failure"&&exported.old_import_roots_exported===false&&exported.provider_cache_exported===false&&exported.runtime_binary_archive_exported===false&&same(exported.allowed_new_objects,[E.paths.object]));
 ck("export.exact_known_omissions",same(exported.omitted_regular_files.map(r=>r.path).sort(),E.export_omission_expectation.slice().sort())&&exported.omitted_regular_files.every(r=>r.reason==="not_the_new_object")&&exported.omitted_regular_files.length===10);
 ck("export.no_new_object_in_any_member",Object.keys(members).every(p=>!p.endsWith(".olean"))&&Object.keys(members).length===3768);
 const omissions=new Set(E.export_omission_expectation),bootstrapMismatch=[];
 for(const r of G.active_leaf_rows){
  const p=E.bootstrap+r.path;
  if(omissions.has(p)){if(Object.hasOwn(members,p))bootstrapMismatch.push(p+":unexpected");}
  else if(!members[p]||members[p].bytes!==r.bytes||members[p].sha256!==r.sha256)bootstrapMismatch.push(p);
 }
 ck("export.aggregate_all_3644_active_bootstrap_identities",G.active_leaf_rows.length===3644&&bootstrapMismatch.length===0,{actual_leaf_bindings:3644,expected_omissions:10,matched_exported:3634,mismatches:bootstrapMismatch});
 ck("export.member_paths_and_hash_schema",Object.entries(members).every(([p,r])=>safe(p)&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256)));
 const rows=Object.entries(files).filter(([p])=>p.startsWith("custody/")).map(([p,t])=>({path:p.slice(8),...fp(t)})).sort((a,b)=>a.path.localeCompare(b.path));
 const actualRows=G.custody_packet.tree.filter(r=>r.type==="blob");
 ck("custody.exact_fourteen_complete_files",rows.length===14&&actualRows.length===14&&actualRows.every(a=>rows.some(r=>r.path===a.path&&r.mode===a.mode&&r.bytes===a.size&&r.git_blob_sha1===a.sha)));
 ck("custody.packet_reconstruction",H.buildGitTree(rows,H).sha===G.custody_packet.sha&&G.custody_packet.sha==="3a90a592f90547f2c79a53d9b3dcd23345339974"&&G.custody_packet.truncated===false);
 ck("custody.raw_exact_parent",G.custody_commit.sha===A.custody_commit&&G.custody_commit.sha==="cc11e035c0a1c4d20760e5dfadf71dbc8a6f722d"&&same(G.custody_commit.parents.map(p=>p.sha),[A.log_commit])&&G.custody_commit.tree.sha==="8ecb476889a94c03d998af8b57c91dc78f0d49ee");
 ck("custody.exact_fourteen_additions",G.custody_change_projection.length===14&&G.custody_change_projection.every(p=>p.status==="added"&&rows.some(r=>p.filename===G.custody_root+"/"+r.path&&p.sha===r.git_blob_sha1)));
 let expectedTree=G.custody_commit.tree.sha;
 for(const s of G.custody_spine){
  ck("custody.actual_path_spine:"+s.segment,s.sha===expectedTree&&H.hashEntries(s.entries,H)===s.sha&&s.entries.some(e=>e.path===s.segment&&e.type==="tree"&&e.sha===s.next));
  expectedTree=s.next;
 }
 ck("custody.actual_spine_terminates",expectedTree===G.custody_packet.sha);
 ck("active.exact_commit_and_genuine_parent",G.actual_active_commit.sha===A.head&&same(G.actual_active_commit.parents.map(p=>p.sha),[A.control_review_commit])&&G.actual_active_commit.tree.sha==="4e8b573910f0342eb26a76f8a7f1586ab313b5d3");
 ck("active.exact_3644_leaf_tree",H.buildGitTree(G.active_leaf_rows,H).sha===G.active_packet&&G.active_packet==="d49651a5cca7a9e45214344b76ceb9e24e0a4557");
 ck("active.all_map_hash_bindings",G.active_leaf_rows.every(r=>r.mode==="100644"&&r.sha256===(r.path==="gate_pins.json"?fp(files["reference/active_gate_pins.json"]).sha256:active.files[r.path])));
 ck("active.only_review_pins_and_workflow_delta",G.active_change_projection.length===3&&G.active_change_projection.filter(x=>x.status==="modified").length===2&&G.active_change_projection.some(x=>x.filename===E.workflow&&x.status==="added"&&x.sha===G.active_leaf_rows.find(r=>r.path==="WORKFLOW.yml").git_blob_sha1));
 const failed=checks.filter(r=>!r.passed);
 return {
  schema:1,
  status:failed.length?"FAIL_INDEPENDENT_CASE59_TIMEOUT_EVIDENCE_REVIEW":"PASS_INDEPENDENT_CASE59_TIMEOUT_EVIDENCE_REVIEW_NO_NATIVE_ADMISSION",
  phase:"ACTUAL_ORIGINAL_TERMINAL_FAILURE",
  actual:{head:A.head,run_id:A.run_id,job_id:A.job_id,attempt:A.attempt,workflow_id:A.workflow_id,custody_commit:A.custody_commit},
  native_result:"FAILED_COMPILE_WALL_TIMEOUT",
  stage:{module:E.target.module,stage:"compile",returncode:stage.returncode,timeout:stage.timeout,seconds:stage.seconds,log_bytes:fp(read(compilePath)).bytes},
  accepted_inputs:59,new_accepted_modules:0,native_acceptance:false,
  completed_replay:false,completed_imported_audit:false,new_object:null,
  trace_observation:"Absent from exported original members.",
  new_replay_key_observation:"No target result exists; do not manufacture an explicit null field inside a nonexistent target.",
  hotspot:"UNKNOWN_NO_COMPILER_DIAGNOSTIC_OR_DECLARATION_TRACE",
  projection:{files:6,missing:3,raw_bytes:D.raw_bytes,compressed_bytes:D.compressed_bytes,whole_zip_verified:false},
  check_count:checks.length,checks,failed,
  execution:{pure_DATA:true,success_only_verifier_executions:0,native_executions:0,project_helper_executions:0,original_endpoint_requests:0,ref_mutations:0},
  qualifications:[
   "The inactive CONTEXT preparation and historical source/control reports are preserved evidence. This report assesses the separate actual failed original run.",
   "The unchanged reviewed decoder was executed once on the saved original log before this checker. This checker binds the resulting six whole texts and CRC/SHA/Git identities; the optional reproduction wrapper can repeat that DATA decoding without a provider request.",
   "The original inner ZIP identity and outer artifact metadata are reported only. No complete ZIP inflation or direct original artifact acquisition is claimed.",
   "The decoder retains its qualified undersubscribed-Huffman-tree behavior; universal malformed-DEFLATE rejection is not claimed.",
   "All 59 source/object/symlink snapshot joins and four 5,151-entry runtime guard receipts are checked. Restored binary bytes and every full ZIP member were not freshly read by this bounded assessment.",
   "Complete source and literal imported-audit types preserve the original 17 binders, 14 premises and five conclusion implications as text. Neither replay, imported audit nor axiom certification ran.",
   "The empty compiler log supplies no source-line or declaration hotspot. A later performance repair is a static hypothesis and requires a separate genuinely changed source review.",
   "Existing 59 accepted inputs remain unchanged; this failed attempt admits no new theorem or object."
  ]
 };
}
