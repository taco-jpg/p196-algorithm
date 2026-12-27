function assessDiagnostic59Failure(input,H) {
  const checks=[];const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const F=input.files,Rf=input.reference,J=p=>JSON.parse(F[p]),same=(a,b)=>H.canon(a)===H.canon(b);
  const E=J("log/FROZEN_ORIGINAL_CONTEXT.json"),A=E.actual,run=J("failure/"+E.paths.run),projection=J("failure/ORIGINAL_PROJECTION_RECEIPT.json"),ledger=J("failure/ORIGINAL_ACQUISITION_LEDGER.json"),assessment=J("failure/FAILURE_ASSESSMENT.json"),exported=J("failure/"+E.paths.export_manifest);
  const pin=(name,s,p)=>{const f=H.fingerprint(s);check(name,["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===undefined||f[k]===p[k]));};
  check("actual.identity",A.head==="3efac5a7ebb9542ead0e87fa76a442df3d0dd244"&&A.run_id===52106846824&&A.job_id===161120505044&&A.attempt===1&&A.workflow_id===470280934);
  check("actual.failure_raw",input.failure_raw.sha==="98a98516fe736ce8e79e40d6d5b05c01b4251f7c"&&input.failure_raw.tree.sha==="ab515c02254eb10b1826de7fce2b3da4a65b5ef2"&&same(input.failure_raw.parents.map(x=>x.sha),["01ae14e23d261e57e21d4fe681f2a3cf64b43b65"]));
  check("actual.log_raw",input.log_raw.sha==="01ae14e23d261e57e21d4fe681f2a3cf64b43b65"&&input.log_raw.tree.sha==="95e4d8eee3ad107d97e05de5918d62f344139a01");
  for(const [group,tree,count]of [["failure",input.failure_packet,10],["log",input.log_packet,5]]){
    const rows=tree.tree.filter(x=>x.type==="blob");check("custody.complete_tree."+group,!tree.truncated&&rows.length===count);
    for(const r of rows){const s=F[group+"/"+r.path],p=H.fingerprint(s);check("custody.whole_identity."+group+"/"+r.path,p.bytes===r.size&&p.git_blob_sha1===r.sha&&p.mode===r.mode);}
  }
  pin("original.whole_log",F["log/original.log"],A.original_log_binding);
  check("original.log_exact_pin",A.original_log_binding.bytes===420799&&A.original_log_binding.sha256==="4fa3a56ddeda6e82a7d158146f639853a937e830a7898a813f0ecf3adfb58feb");
  for(const[p,b]of Object.entries(E.reference_bindings))pin("reference.exact."+p,Rf[p],b);
  pin("control.complete_genuine",input.current_control_text,A.control_review_binding);
  pin("active.complete_pins",input.active_pins_text,A.active_pins_binding);
  const control=JSON.parse(input.current_control_text),active=JSON.parse(input.active_pins_text),disabled=JSON.parse(Rf["gate_pins.json"]);
  check("control.genuine_current",control.status==="PASS_EIGHTEENTH_CASE_DECLARATION_PROGRESS59_SOURCE_CONTROL_REVIEW_INACTIVE"&&control.control_approval===true&&control.candidate.commit==="43105ab05b53cc6d8be06e4c9acf0310177386b3");
  check("control.source_current",control.source.sha256===E.target.source_sha256&&control.audit.sha256===E.target.audit_sha256&&control.original_binders===17&&control.original_premises===14&&control.conclusion_implications===5);
  check("active.real_commit",input.active_raw.sha===A.head&&input.active_raw.tree.sha===E.authority.activation.tree&&same(input.active_raw.parents.map(x=>x.sha),["43105ab05b53cc6d8be06e4c9acf0310177386b3"]));
  const replacements=["gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"],actRows=input.active_packet.tree.filter(x=>x.type==="blob"),byPath=new Map(actRows.map(x=>[x.path,x]));
  check("active.complete_4684",!input.active_packet.truncated&&input.active_packet.sha===E.authority.activation.packet&&actRows.length===4684);
  check("active.all4682_immutable",input.disabled_rows.filter(x=>!replacements.includes(x.path)).every(r=>{const a=byPath.get(r.path);return a&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&a.mode===r.mode;}));
  for(const[p,s]of [["gate_pins.json",input.active_pins_text],["INDEPENDENT_CONTROL_REVIEW.json",input.current_control_text]]){const f=H.fingerprint(s),a=byPath.get(p);check("active.replacement."+p,a&&a.sha===f.git_blob_sha1&&a.size===f.bytes&&a.mode==="100644");}
  check("active.only_four_config_fields",same(Object.keys(disabled).filter(k=>!["enabled","control_review","activation_blockers","files"].includes(k)).map(k=>[k,disabled[k]]),Object.keys(active).filter(k=>!["enabled","control_review","activation_blockers","files"].includes(k)).map(k=>[k,active[k]])));
  check("active.enabled_scope_fence",active.enabled===true&&same(active.activation_blockers,[])&&active.native_task_fence===2&&same(active.new_scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3})&&active.control_review.sha256===A.control_review_binding.sha256);
  check("active.approved_limits",same(active.limits,E.limits)&&same(E.limits,{memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864}));
  check("active.exact_three_path_delta",input.active_normal.files.length===3&&input.active_normal.files.every(x=>x.filename===E.authority.activation.workflow_path?x.status==="added"&&x.sha===H.fingerprint(Rf["WORKFLOW.yml"]).git_blob_sha1:replacements.some(p=>x.filename===E.candidate_root+"/"+p&&x.status==="modified")));
  const meta=J("log/TERMINAL_RUN.json"),jobs=J("log/TERMINAL_JOBS.json"),matched=jobs.jobs.filter(x=>x.id===A.job_id),job=matched[0]||{};
  check("metadata.actual_failed_run",meta.id===A.run_id&&meta.run_attempt===A.attempt&&meta.head_sha===A.head&&meta.workflow_id===A.workflow_id&&meta.head_branch===E.branch&&meta.status==="completed"&&meta.conclusion==="failure");
  check("metadata.actual_failed_job",matched.length===1&&job.run_id===A.run_id&&job.run_attempt===A.attempt&&job.head_sha===A.head&&job.status==="completed"&&job.conclusion==="failure");
  check("metadata.verify_failed_preservation_passed",job.steps.find(x=>x.number===5)?.conclusion==="failure"&&[3,4,6,7].every(n=>job.steps.find(x=>x.number===n)?.conclusion==="success"));
  check("ledger.LOG1_ART0",ledger.original_intake_owner==="Root64"&&ledger.original_log.used===1&&ledger.original_log.status==="CLOSED_DURABLE_WHOLE_ORIGINAL"&&ledger.original_artifact.used===0&&ledger.original_artifact.status==="UNREQUESTED");
  check("ledger.original_identity",ledger.head===A.head&&ledger.run_id===A.run_id&&ledger.job_id===A.job_id&&ledger.attempt===A.attempt&&ledger.workflow_id===A.workflow_id);
  check("ledger.decoder_one_success_verifier_zero",ledger.decoder_invocations===1&&ledger.success_verifier_invocations===0);

  const moduleStem=E.target.module.split(".").pop();
  const records=[];
  for(const line of F["log/original.log"].split("\n")){const m=line.match(/^\d{4}-\d\d-\d\dT[^ ]+Z P196_EVIDENCE_JSON (\{.*\})$/);if(m)records.push(JSON.parse(m[1]));}
  const announced=records.filter(x=>x.kind==="file"),chunks=records.filter(x=>x.kind==="chunk"),completed=records.filter(x=>x.kind==="complete"),c=completed[0]||{},contract=JSON.parse(Rf["CURRENT_PROJECTION_CONTRACT.json"]);
  check("projection.record_counts",announced.length===6&&chunks.length===15&&completed.length===1&&records.length===22);
  check("projection.completed_transport_not_acceptance",c.kind==="complete"&&c.scope==="POST_PRESERVATION_BYTE_PROJECTION"&&c.projection_schema==="p196-evidence-gzip-base64-v1"&&c.transport_complete===true&&c.all_expected_members_present===false&&c.recorded_job_status==="failure"&&c.native_acceptance_claimed===false&&c.projected_partial_objects_are_not_accepted===true);
  check("projection.no_extra_execution",["native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests"].every(k=>c[k]===0));
  const missing=[E.prefix+"evidence/"+moduleStem+".imported_audit.log",E.prefix+"evidence/"+moduleStem+".official_replay.log",E.paths.object].sort();
  check("projection.nine_exact_paths",same(c.expected_paths,contract.expected_paths)&&c.expected_paths.length===9);
  check("projection.three_expected_absences",same(c.missing_files.map(x=>x.path).sort(),missing)&&c.missing_files.every(x=>x.reason==="absent_from_preserved_original")&&same(projection.missing_files,c.missing_files));
  check("projection.six_present",same(c.files,announced.map(({kind,...row})=>row))&&same(projection.files.map(x=>x.path),announced.map(x=>x.path))&&new Set(announced.map(x=>x.path)).size===6&&same([...announced.map(x=>x.path),...missing].sort(),c.expected_paths.slice().sort()));
  check("projection.sizes_and_bounds",c.raw_bytes===1499034&&c.compressed_bytes===267507&&c.raw_bytes===announced.reduce((s,x)=>s+x.bytes,0)&&c.compressed_bytes===announced.reduce((s,x)=>s+x.compressed_bytes,0)&&c.raw_bytes<=contract.raw_total_bound&&c.compressed_bytes<=contract.compressed_total_bound);
  check("projection.receipt_join",projection.status==="PASS_COMPLETE_COMPACT_ORIGINAL_PROJECTION_DATA"&&projection.file_count===6&&projection.chunk_count===15&&projection.raw_bytes===c.raw_bytes&&projection.compressed_bytes===c.compressed_bytes&&projection.echoes===4&&projection.recorded_job_status==="failure"&&projection.native_acceptance===false&&same(projection.original_inner_archive,c.original_inner_archive));
  function crc32(bytes){let v=0xffffffff;for(const b of bytes){v^=b;for(let n=0;n<8;n++)v=(v>>>1)^((v&1)?0xedb88320:0);}return((v^0xffffffff)>>>0).toString(16).padStart(8,"0");}
  for(const a of announced){
    const body=F["failure/"+a.path],p=H.fingerprint(body),r=projection.files.find(x=>x.path===a.path),cs=chunks.filter(x=>x.path===a.path);
    check("projection.raw_identity."+a.path,p.bytes===a.bytes&&p.sha256===a.sha256&&r&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob_sha1);
    check("projection.crc_modes."+a.path,crc32(H.utf8(body))===a.crc32&&r.crc32===a.crc32&&a.original_zip_mode_raw===33188&&a.original_zip_mode===420&&a.original_permission_mode===420&&r.original_zip_mode_raw===33188&&r.original_zip_mode===420&&r.original_permission_mode===420);
    check("projection.chunk_metadata."+a.path,a.encoding==="gzip+base64"&&cs.length===a.chunks&&cs.every((x,i)=>x.index===i&&x.offset===cs.slice(0,i).reduce((s,y)=>s+y.bytes,0)&&x.bytes<=contract.chunk_bytes)&&cs.reduce((s,x)=>s+x.bytes,0)===a.compressed_bytes);
  }
  check("projection.no_unknown_chunk_paths",chunks.every(x=>announced.some(y=>y.path===x.path)));
  const source=F["failure/"+E.paths.source],audit=F["failure/"+E.paths.audit],sr=JSON.parse(Rf["diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"]),ep=JSON.parse(Rf["ENDPOINTS.json"]).endpoints[0];
  check("source.actual_exact_current",source===Rf[E.target.source_file]&&H.fingerprint(source).bytes===107372&&H.fingerprint(source).sha256==="83ed632e6fa53f48a5e11b026f649c44257f6c7a4c6e59e746a3372b924bf8c7");
  check("audit.actual_exact_current",audit===Rf[E.target.audit_file]&&H.fingerprint(audit).bytes===13914&&H.fingerprint(audit).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
  check("source.full_statement",sr.status==="PASS_UNCOMPILED"&&source.includes(sr.complete_source_type)&&sr.complete_source_type===sr.full_type&&sr.complete_source_type===ep.literal_type);
  check("audit.full_literal_type",audit.includes(sr.complete_literal_audit_type)&&sr.complete_literal_audit_type===sr.full_literal_type&&sr.complete_literal_audit_type===ep.audit_literal_type);
  check("source.original_17_14_5",sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&ep.explicit_arguments===17&&ep.proof_premises===14&&ep.conclusion_implications===5&&ep.public_telescope===sr.public_telescope&&source.includes(sr.public_telescope)&&audit.includes(sr.public_telescope));
  const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  check("source.exact_imports",same(imports(source),E.target.source_imports));
  check("audit.exact_import",same(imports(audit),E.target.audit_imports));
  check("source.strict_options",source.includes("set_option Elab.async false")&&source.includes("set_option autoImplicit false")&&!/^\s*(?:axiom|opaque)\b/m.test(source));
  const markers=[...source.matchAll(/^  h\.putStr "(P196_CASE59_DECLARATION_PROGRESS [^"\n]*)"$/gm)].map(x=>JSON.parse('"'+x[1]+'"'));
  check("markers.exact_50_source_commands",markers.length===50&&markers.slice(0,49).every((x,i)=>x.startsWith("P196_CASE59_DECLARATION_PROGRESS BEGIN "+String(i+1).padStart(2,"0")+" "))&&markers[49]==="P196_CASE59_DECLARATION_PROGRESS DECLARATIONS_COMPLETE 49\n");
  check("markers.literal_physical_output",source.split('let h ← IO.FS.Handle.mk "/dev/stdout" .append').length-1===50&&source.split("\n  h.flush\n").length-1===50);
  const compilePath=E.prefix+"evidence/"+moduleStem+".compile.log",compile=F["failure/"+compilePath],lines=compile.split("\n"),first=lines[0],resourcePrefix="P196_CASE59_NATIVE_LIMITS ";
  const expectedResource={observed_child_limits:{cpu_seconds:[300,300],cpus:1,memory_bytes:[8589934592,8589934592],stack_bytes:[67108864,67108864]},parent_wall_timeout_seconds:300,schema:"p196-case59-declaration-progress-child-limits-v1"};
  check("resource.exact_first_line",first===resourcePrefix+JSON.stringify(expectedResource)&&same(JSON.parse(first.slice(resourcePrefix.length)),expectedResource));
  check("markers.exact_39_prefix_only",compile===first+"\n"+markers.slice(0,39).join("")&&H.fingerprint(compile).bytes===2662&&H.fingerprint(compile).sha256==="f4eca66fba2b30db8fa73cfefd76d5a8f50dd8c9da7429da1ed5ed44d6323f01");
  check("markers.observed_boundary",markers[38]==="P196_CASE59_DECLARATION_PROGRESS BEGIN 39 future_eighteen_eighteen_scalar\n"&&markers[39]==="P196_CASE59_DECLARATION_PROGRESS BEGIN 40 future_eighteen_eighteen_filter\n"&&!compile.includes(markers[39])&&!compile.includes("DECLARATIONS_COMPLETE"));
  const st=run.stages[0],objectAbs="/home/runner/work/_temp/"+E.paths.object,cwd="/home/runner/work/_temp/"+E.prefix+"lean";
  check("native.exact_receipt_schema_head",run.schema==="p196-r64-eighteenth-case-declaration-progress-native-v1-receipt"&&run.status==="failed"&&run.source_commit===A.head&&run.pins_sha256===H.fingerprint(input.active_pins_text).sha256&&same(run.scope,E.scope));
  check("native.only_compile_stage",run.stages.length===1&&st.stage==="compile"&&st.module===E.target.module&&st.status==="failed"&&run.targets.length===0);
  check("native.exact_command_cwd",same(st.command,[E.compiler,...E.flags,"-o",objectAbs,E.target.module.replaceAll(".","/")+".lean"])&&st.cwd===cwd&&st.log===moduleStem+".compile.log");
  check("native.timeout124",st.returncode===124&&st.timeout===true&&st.seconds===300.01872802400004&&st.seconds>=300&&st.seconds<301&&st.log_sha256===H.fingerprint(compile).sha256);
  check("native.only_one_process_no_old_work",run.native_processes_started===1&&run.native_launch_attempts===1&&run.old_source_compilations===0&&run.old_replays===0&&run.version_probes===0&&run.canonical_key_updates===0&&run.canonical_activation===false);

  const accepted=JSON.parse(Rf["accepted_imports.json"]),closure=JSON.parse(Rf["EXACT_SOURCE_CLOSURE.json"]);
  check("restore.exact59_manifest",accepted.imports.length===59&&new Set(accepted.imports.map(x=>x.module)).size===59&&H.fingerprint(Rf["accepted_imports.json"]).sha256===E.accepted_imports_sha256&&E.accepted_import_count===59);
  check("restore.exact_snapshot",Object.keys(run.accepted_import_snapshot).length===59&&same(run.accepted_import_snapshot,E.expected_snapshot)&&Object.keys(run.accepted_import_links).length===59);
  for(const row of accepted.imports){
    const rel=row.module.replaceAll(".","/")+".olean",link=run.accepted_import_links[rel],exp=exported.members[E.prefix+"evidence/imports/"+row.module.replaceAll(".","/")+".lean"];
    check("restore.recorded_object_and_link."+row.module,run.accepted_import_snapshot[rel]===row.object.sha256&&link?.object_sha256===row.object.sha256&&link.target==="/home/runner/work/_temp/"+E.stem+"-native-imports/"+rel);
    check("restore.exported_source_identity."+row.module,exp?.bytes===row.source.bytes&&exp?.sha256===row.source.sha256);
  }
  const reached=new Set(),walk=m=>{if(reached.has(m))return;reached.add(m);for(const d of run.source_graph[m]||[])if(Object.hasOwn(run.source_graph,d))walk(d);};walk(E.target.module);
  check("closure.exact_graph",same(run.source_graph,E.expected_graph)&&same(closure.graph,E.expected_graph)&&Object.keys(run.source_graph).length===60&&reached.size===60);
  check("closure.edges60_97_5",closure.total_nodes===60&&closure.project_edges===97&&closure.standard_edges===5&&Object.values(run.source_graph).flat().filter(x=>x!=="Std").length===97&&Object.values(run.source_graph).flat().filter(x=>x==="Std").length===5);
  for(const [label,p]of [["stage",st.postcheck],["latest",run.latest_postcheck],["failure",run.failure_postcheck]]){
    check("restore.recorded_postcheck."+label,p.status==="passed"&&p.accepted_import_count===59&&p.actual_link_count===59&&same(p.new_object_hashes,{})&&same(p.failures,[]));
  }
  check("restore.recorded_object_modes",st.postcheck.restored_objects.status==="passed"&&st.postcheck.restored_objects.count===59&&same(st.postcheck.mode_failures,[])&&run.failure_import_modes.status==="passed");
  check("runtime.exact_bound_description",same(run.runtime,E.runtime)&&H.fingerprint(Rf["runtime_manifest.json"]).sha256===E.runtime_manifest_identity.sha256);
  for(const [label,p]of [["before",run.runtime_inventory_before_native],["stage_after",st.postcheck.runtime],["failure_after",run.failure_runtime_postcheck]]){
    check("runtime.recorded_inventory."+label,p.status==="passed"&&p.manifest_sha256===E.runtime_manifest_identity.sha256&&p.declared_records===5145&&p.actual_entries===5151&&p.declared_regular_files===4672&&p.expected_records_sha256===E.runtime_records_sha256&&p.actual_records_sha256===E.runtime_records_sha256&&same(p.missing,[])&&same(p.extra,[])&&same(p.changed,[]));
    check("runtime.parent_directory_modes."+label,Object.keys(p.hydrator_parent_directories).length===6&&Object.values(p.hydrator_parent_directories).every(x=>x.type==="directory"&&x.mode===493));
  }
  check("export.exact_failure_policy",exported.schema==="p196-r64-eighteenth-case-exclusion-evidence-export-v1"&&exported.job_status==="failure"&&exported.old_import_roots_exported===false&&exported.provider_cache_exported===false&&exported.runtime_binary_archive_exported===false&&same(exported.allowed_new_objects,[E.paths.object]));
  check("export.complete_reported_4808_rows",Object.keys(exported.members).length===4808&&Object.entries(exported.members).every(([p,x])=>p&&!p.startsWith("/")&&!p.split("/").includes("..")&&Number.isSafeInteger(x.bytes)&&x.bytes>=0&&/^[a-f0-9]{64}$/.test(x.sha256)));
  check("export.exact_ten_omissions",exported.omitted_regular_files.length===10&&same(exported.omitted_regular_files.map(x=>x.path).sort(),E.export_omission_expectation.slice().sort())&&exported.omitted_regular_files.every(x=>x.reason==="not_the_new_object"));
  for(const p of [E.paths.source,E.paths.audit,E.paths.run,compilePath,E.paths.bootstrap_log]){
    const actual=H.fingerprint(F["failure/"+p]),m=exported.members[p];check("export.selected_original."+p,m&&m.bytes===actual.bytes&&m.sha256===actual.sha256);
  }
  for(const p of missing.concat([E.paths.trace]))check("export.absent."+p,!Object.hasOwn(exported.members,p)&&!Object.hasOwn(F,"failure/"+p));
  for(const [p,s]of [["gate_pins.json",input.active_pins_text],["INDEPENDENT_CONTROL_REVIEW.json",input.current_control_text]]){
    const x=exported.members[E.bootstrap+p],fp=H.fingerprint(s);check("export.actual_bootstrap."+p,x&&x.bytes===fp.bytes&&x.sha256===fp.sha256);
  }
  const bootstrap=JSON.parse(F["failure/"+E.paths.bootstrap_log]);
  check("bootstrap.preflight59_only",bootstrap.status==="preflight_passed"&&same(bootstrap.scope,E.scope)&&bootstrap.native_processes_started===0);
  const artifact=J("failure/ORIGINAL_ARTIFACT_METADATA.json"),art=artifact.provider_result.artifacts;
  check("artifact.metadata_only_ART0",artifact.status==="METADATA_ONLY_NO_DOWNLOAD"&&artifact.artifact_requests===0&&art.length===1&&art[0].id===17974938101&&art[0].size_in_bytes===79423911&&art[0].digest==="sha256:41facb71d6c14cdc636798dc849bdb853f44381befc4bf9f87ab39ad71127b2c"&&art[0].workflow_run.id===A.run_id&&art[0].workflow_run.head_sha===A.head);
  check("assessment.exact_observation",assessment.compile.returncode===st.returncode&&assessment.compile.timeout===st.timeout&&assessment.compile.seconds===st.seconds&&assessment.compile.marker_count===39&&assessment.compile.last_marker===markers[38].trimEnd()&&assessment.compile.log_binding.sha256===H.fingerprint(compile).sha256&&assessment.accepted_pool===59);
  check("closure.no_new_acceptance",run.status==="failed"&&run.targets.length===0&&same(st.postcheck.new_object_hashes,{})&&projection.native_acceptance===false&&c.native_acceptance_claimed===false);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_INDEPENDENT_DIAGNOSTIC_FAILURE_DATA":"PASS_INDEPENDENT_DIAGNOSTIC_FAILURE_DATA_NO_NATIVE_ACCEPTANCE",check_count:checks.length,failed:failed.length,checks,
    actual:{head:A.head,run_id:A.run_id,job_id:A.job_id,attempt:A.attempt,workflow_id:A.workflow_id},
    observed:{stage:"compile",returncode:st.returncode,timeout:st.timeout,seconds:st.seconds,marker_count:39,last_marker:markers[38].trimEnd(),next_marker_absent:markers[39].trimEnd(),recorded_restored_inputs:59,new_object:null,replay:null,imported_audit:null},
    qualification:{phase:"ACTUAL_TERMINAL_FAILURE_EVIDENCE",compressed_bytes_independently_inflated:false,original_zip_acquired_or_inflated:false,root_decoder_invocations_reused:1,reviewer_decoder_invocations:0,success_verifier_invocations:0,reviewer_original_provider_requests:0,project_execution:0,recorded_restore_runtime_guards_not_fresh_binary_reads:true,earlier_declaration_acceptance:false,within_tactic_hotspot_identified:false,native_acceptance:false,P196:"UNDECIDED"}};
}
assessDiagnostic59Failure;
