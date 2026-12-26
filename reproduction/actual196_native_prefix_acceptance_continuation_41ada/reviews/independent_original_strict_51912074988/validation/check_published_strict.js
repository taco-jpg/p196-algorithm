"use strict";
return function validatePublishedPrefixStrict(I,H,carrierRaw){
 const checks=[];
 const check=(name,ok,detail)=>{checks.push({name,pass:ok===true,...(detail===undefined?{}:{detail})});return ok===true;};
 const eq=(name,a,b)=>check(name,H.json(a)===H.json(b));
 const id=(name,raw,pin)=>{const a=H.identity(raw);for(const k of ["git_blob","sha256","bytes"])if(pin[k]!==undefined)eq(name+"."+k,a[k],pin[k]);return a;};
 const get=(key)=>JSON.parse(I.source_files[key].raw);
 const raw=(role)=>I.raw_files[role].raw;
 const doc=(role)=>JSON.parse(raw(role));
 const cfg=I.config,p=JSON.parse(I.files.primary.raw),cust=JSON.parse(I.files.custody.raw),root=JSON.parse(I.files.input.raw);
 const plan=get("operations/plan.json"),dispatch=get("operations/dispatch.json"),peer=get("operations/independent_hosted_review.json");
 const sourcePeer=get("compile_source/independent_source_API_review.json"),contract=get("compile_source/first_compile_contract.json");
 const inv=get("compile_source/harness/import_inventory.json"),endpoints=get("compile_source/harness/endpoint_plan.json");
 const inputs=get("compile_source/harness/execution_inputs.json"),requirements=get("operations/requirements.json");
 const imports=get("operations/accepted_imports.json"),binding=get("operations/dependency_binding.json");
 const acceptedSource=get("operations/reference/accepted_source_inventory.json"),acceptance=get("operations/acceptance_contracts.json");
 const prior=get("operations/original_failure_contract.json"),priorResult=get("operations/original_failure/failure_verification.json");
 const receipt=doc("compiler_stage_receipt"),report=doc("compiled_only_report"),installation=doc("installation_receipt");
 const invocation=doc("compile_invocation"),started=doc("compiler_stage_started"),mirrors=doc("compiler_stage_mirrors");
 const restored=doc("restored_inputs"),ready=doc("native_runtime_ready"),layout=doc("runtime_layout_receipt"),download=doc("download_receipt");
 const source=raw("compiler_stage_source_snapshot"),sourceID=H.identity(source),closed=get("custody/closed_original_intake_binding.json");
 const rootDir="/workspace/scratch/41adaf5a294f/",base=rootDir+"anchored_successor_normalization/native/lean/";
 const moduleName="P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation";
 const sourcePath=base+moduleName.replace(/\./g,"/")+".lean",objectPath=sourcePath.replace(/\.lean$/,".olean");
 for(const [k,f] of Object.entries(I.files))id("published."+k,f.raw,f.id);
 for(const [k,f] of Object.entries(I.raw_files))id("raw."+k,f.raw,f.id);
 for(const [k,f] of Object.entries(I.source_files))id("source."+k,f.raw,f.id);
 id("published.object_carrier",carrierRaw,I.object_carrier_descriptor);
 eq("primary.commit",cfg.primary_commit,"9cbe8ac6a576923ed6f03b4e801d1c1cd431c9b5");
 eq("activation.exact",I.activation_metadata.sha,cfg.activation);
 eq("activation.one_parent",I.activation_metadata.parents.map(x=>x.sha),[peer.reviewed_commit]);
 eq("activation.reviewed_parent",peer.reviewed_commit,"6771faccfa69e294f51fe25da7f53f5cb2d5cda7");
 eq("dispatch.parent",dispatch.expected_parent,peer.reviewed_commit);
 eq("dispatch.schema",dispatch.schema,plan.dispatch_schema);
 eq("dispatch.mode",dispatch.mode,"FIRST_NEW_TARGET_COMPILE_ONLY");
 eq("dispatch.peer",dispatch.independent_review_sha256,I.source_files["operations/independent_hosted_review.json"].id.sha256);
 eq("peer.required_status",peer.status,plan.required_review_status);
 eq("peer.compile_status",peer.compile_status,"PASS_NATIVE_PREFIX_ACCEPTANCE_CONTINUATION_BOOLEAN_REDUCTION_REPAIR_FIRST_COMPILE_SOURCE");
 const filePins={
 plan_sha256:"operations/plan.json",source_manifest_sha256:"operations/source_manifest.json",
 requirements_sha256:"operations/requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",
 execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"activation/workflow.yml",
 dependency_binding_sha256:"operations/dependency_binding.json",compile_contract_sha256:"compile_source/first_compile_contract.json",
 acceptance_contracts_sha256:"operations/acceptance_contracts.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",
 endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",
 accepted_import_receipt_sha256:"operations/accepted_imports.json",original_failure_contract_sha256:"operations/original_failure_contract.json"
 };
 for(const [k,path] of Object.entries(filePins)){
   const hash=I.source_files[path].id.sha256;eq("dispatch.actual."+k,dispatch[k],hash);eq("peer.actual."+k,peer[k],hash);
   if(plan[k]!==undefined)eq("plan.actual."+k,plan[k],hash);
 }
 for(const k of peer.actual_dispatch_hash_selectors)eq("dispatch.complete."+k,dispatch[k],peer[k]);
 eq("dispatch.digest_count",peer.actual_dispatch_hash_selectors.length,20);
 eq("dispatch.direct_fields",peer.actual_dispatch_direct_selectors,["independent_review_sha256","schema","mode","expected_parent"]);
 for(const [k,v] of Object.entries(acceptance.source_api.required_fields))eq("adopted_source_api."+k,sourcePeer[k],v);
 eq("source.reviewed_commit",sourcePeer.reviewed_commit,plan.compile_preparation_commit);
 for(const [label,d] of Object.entries({primary:p,plan,peer,sourcePeer,contract,inv,endpoints,inputs,binding,receipt,report})){
   eq("module."+label,d.module,moduleName);
   eq("source_hash."+label,d.source_sha256,sourceID.sha256);
   if(d.source_bytes!==undefined)eq("source_bytes."+label,d.source_bytes,sourceID.bytes);
 }
 eq("source.git",sourceID.git_blob,"89afc3fed3b4069ef83cedfa3373f662e96743fd");
 eq("source.exact_bytes",sourceID.bytes,17533);
 eq("source.unchanged_snapshot",source,I.source_files["compile_source/PrefixAcceptanceContinuation.lean.txt"].raw);
 eq("source.review_hash",sourceID.sha256,"a21897e7e0d3da0afb4bd96c712fcceaab21c18f3b41ec2c575cbf80085537ba");
 eq("same_source_inputs",root.source,source);
 eq("raw_receipt.primary_input",root.receipt,receipt);eq("raw_report.primary_input",root.report,report);
 eq("raw_installation.primary_input",root.installation,installation);eq("raw_invocation.primary_input",root.invocation,invocation);
 eq("raw_inventory.primary_input",root.inventory,inv);eq("raw_inputs.primary_input",root.execution_inputs,inputs);
 eq("raw_plan.primary_input",root.plan,plan);eq("raw_log.primary_input",root.compiler_log,raw("compiler_stage_log"));
 eq("raw_binding.primary_input",root.binding,cust.binding);eq("closed_binding",closed,cust.binding);
 eq("custody.original_records",cust.records,root.records);eq("custody.original_files",cust.files,root.publication_rows);
 for(const [k,v] of Object.entries({source_commit:cfg.activation,run_id:cfg.run_id,job_id:cfg.job_id,attempt:cfg.attempt,provider_conclusion:"success",job_conclusion:"success",original_log_requests:1,decoder_invocations:1,original_artifact_reads:0,original_intake_closed:true,artifact_status:"UNREAD",new_current_source_compiler_calls:1}))eq("original_binding."+k,closed[k],v);
 eq("original_binding.branch",closed.branch,plan.branch);eq("original_binding.workflow",closed.workflow,plan.workflow_path);
 eq("original_binding.event",closed.event,"push");eq("original_binding.artifact_id",closed.artifact.id,cfg.artifact_id);
 eq("original_binding.artifact_head",closed.artifact.workflow_run.head_sha,cfg.activation);
 eq("original_binding.artifact_run",closed.artifact.workflow_run.id,cfg.run_id);
 eq("report.source_commit",report.source_commit,cfg.activation);eq("report.run_id",report.run_id,cfg.run_id);eq("report.attempt",report.run_attempt,cfg.attempt);
 for(const k of ["source_commit","run_id","job_id","attempt"])eq("primary_origin."+k,p[k],closed[k]);
 eq("invocation.source_commit",invocation.source_commit,cfg.activation);
 eq("custody.source_log_commit",cust.original_log_publication_commit,"6b0292a78966ba872dcf3f1303db67481b2838ae");
 const originalLogRow=I.directory_identities.binding_directory.find(r=>r.name==="original_job_log.txt");
 eq("original_stdout.immutable_git",originalLogRow.git_blob,cust.original_log.git_blob);
 eq("original_stdout.immutable_size",originalLogRow.bytes,closed.original_log_bytes);
 eq("original_stdout.sha",cust.original_log.sha256,closed.original_log_sha256);
 eq("original_stdout.no_read",I.review_constraints.original_log_reads,0);

 const manifest=get("operations/source_manifest.json");
 const compileRows=I.scoped_trees.compile_source.tree.filter(r=>r.type==="blob");
 eq("compile_source.count",compileRows.length,7);
 for(const row of compileRows){const f=I.source_files["compile_source/"+row.path];eq("compile_tree."+row.path+".git",f.id.git_blob,row.sha);eq("compile_tree."+row.path+".size",f.id.bytes,row.size);}
 for(const pin of plan.compile_source_files){
   const path=pin.path;
   const f=I.source_files["compile_source/"+path];check("compile_file.exists."+path,!!f);
   if(f){eq("compile_file.hash."+path,f.id.sha256,pin.sha256);eq("compile_file.bytes."+path,f.id.bytes,pin.bytes);}
 }
 eq("inventory.count",inv.modules.length,30);eq("inventory.unique",new Set(inv.modules.map(r=>r.module)).size,30);
 eq("inventory.accepted_count",inv.accepted_dependency_modules,30);eq("inventory.closure",inv.prospective_total_module_closure,31);
 eq("original_inventory.count",acceptedSource.modules.length,30);eq("original_inventory.pending",acceptedSource.pending_import_modules,[]);
 eq("inventory.source_receipt_hash",inv.source_inventory_sha256,I.source_files["operations/reference/accepted_source_inventory.json"].id.sha256);
 eq("source_peer.original_inventory",sourcePeer.import_inventory_sha256,I.source_files["operations/reference/accepted_source_inventory.json"].id.sha256);
 eq("binding.inventory",binding.runtime_inventory_sha256,I.source_files["compile_source/harness/import_inventory.json"].id.sha256);
 const byModule=Object.fromEntries(inv.modules.map(r=>[r.module,r]));
 const oldByModule=Object.fromEntries(acceptedSource.modules.map(r=>[r.module,r]));
 const pairs=Object.fromEntries(inv.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
 eq("binding.exact_accepted_pairs",binding.accepted_module_pins,pairs);
 eq("inventory.endpoints_dependencies",endpoints.dependencies,inv.modules.map(r=>r.module));
 const direct=[...source.matchAll(/^import\s+(P196[\w.]*)\s*$/gm)].map(x=>x[1]);
 eq("source.direct_import",direct,["P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"]);
 eq("inventory.direct_import",inv.direct_p196_imports,direct);eq("source_inventory.direct_import",acceptedSource.direct_p196_imports,direct);
 const reached=new Set(),visiting=new Set();let graphValid=true;
 function visit(n){if(reached.has(n))return;if(!byModule[n]||visiting.has(n)){graphValid=false;return;}visiting.add(n);for(const d of byModule[n].direct_p196_imports)visit(d);visiting.delete(n);reached.add(n);}
 for(const n of direct)visit(n);
 check("closure.acyclic_and_all_imports_present",graphValid);
 eq("closure.actual_transitive_set",[...reached].sort(),Object.keys(pairs).sort());
 check("closure.constructor_is_not_an_import",!Object.keys(pairs).some(n=>n.endsWith(".Seed196Constructor")));
 eq("plan.constructor_not_import",plan.constructor_is_not_an_import,true);
 eq("parent.canonical_summary_status",get("operations/reference/native_cnf_canonical_summary.json").status,"passed");
 for(const row of inv.modules){
   const old=oldByModule[row.module];
   check("accepted_original.exists."+row.module,!!old);
   for(const field of ["source_sha256","object_sha256","source_bytes","object_bytes","direct_p196_imports"])eq("accepted_original."+row.module+"."+field,row[field],old?.[field]);
   if(row.accepted_module_key!==undefined)eq("accepted_original."+row.module+".key",row.accepted_module_key,old.accepted_module_key);
 }
 const expected31={...pairs,[moduleName]:{source:sourceID.sha256,object:cfg.object.sha256}};
 eq("report.exact_installed_31_closure",report.complete_closure,expected31);
 eq("report.accepted_count",report.accepted_dependencies,30);
 const expected71=Object.fromEntries(requirements.destinations.map(r=>[r.path,r.sha256]));
 const input71=Object.fromEntries(inputs.protected_files.map(r=>[r.path,r.sha256]));
 eq("requirements.71_unique_rows",requirements.destinations.length,Object.keys(expected71).length);
 eq("requirements.exact71",Object.keys(expected71).length,71);
 eq("inputs.exact71",inputs.protected_files.length,71);eq("inputs.exact_requirements",input71,expected71);
 for(const r of requirements.destinations){const p=inputs.protected_files.find(x=>x.path===r.path);eq("protected_input.size."+r.path,p?.bytes,r.bytes);}
 eq("restoration.exact71",restored.restored_files,expected71);
 eq("restoration.requirements_hash",restored.requirements_sha256,I.source_files["operations/requirements.json"].id.sha256);
 eq("restoration.imports",restored.source_object_import_pairs,30);
 eq("invocation.exact71",invocation.prior_protected_files,expected71);
 const expected72={...expected71,[sourcePath]:sourceID.sha256};
 eq("receipt.exact72_before",receipt.protected_inputs_before,expected72);
 eq("receipt.exact72_after",receipt.protected_inputs_after,expected72);
 eq("receipt.unchanged",receipt.protected_inputs_unchanged,true);
 eq("receipt.count72",Object.keys(receipt.protected_inputs_before).length,72);
 check("target_not_an_old_import",!(sourcePath in expected71)&&!(objectPath in expected71));
 const expected60={};
 for(const row of inv.modules)for(const [kind,suffix] of [["source",".lean"],["object",".olean"]]){
   const path=rootDir+row[kind],hash=row[kind+"_sha256"],bytes=row[kind+"_bytes"];
   expected60[path]=hash;
   eq("import_protection."+row.module+"."+kind,receipt.protected_inputs_before[path],hash);
   eq("import_restoration."+row.module+"."+kind,restored.restored_files[path],hash);
   eq("import_size."+row.module+"."+kind,requirements.destinations.find(r=>r.path===path)?.bytes,bytes);
   check("import_path."+row.module+"."+kind,path===base+row.module.replace(/\./g,"/")+suffix);
 }
 eq("accepted_imports.exact60",Object.fromEntries(imports.protected_files.map(r=>[r.path,r.sha256])),expected60);
 eq("accepted_imports.rows",imports.protected_files.length,60);
 for(const [path,hash] of Object.entries(expected72)){
   eq("before.each."+path,receipt.protected_inputs_before[path],hash);
   eq("after.each."+path,receipt.protected_inputs_after[path],hash);
 }
 eq("installation.original_rows",installation.old_protected_rows,71);
 eq("installation.unchanged",installation.old_protected_inputs_unchanged,true);
 eq("installation.prepared_commit",installation.prepared_commit,sourcePeer.reviewed_commit);
 eq("installation.source",installation.source_sha256,sourceID.sha256);
 eq("installation.harness",installation.harness_sha256,plan.harness_sha256);
 eq("installation.inputs",installation.inputs_sha256,plan.execution_inputs_sha256);
 eq("installation.contract",installation.compile_contract_sha256,I.source_files["compile_source/first_compile_contract.json"].id.sha256);
 eq("invocation.installation_hash",invocation.installation_receipt_sha256,I.raw_files.installation_receipt.id.sha256);
 eq("invocation.command",invocation.command,plan.compiler_command);
 eq("installation.seven_rows",installation.installed.length,7);
 const installMap={
 [sourcePath.slice(rootDir.length)]:"compile_source/PrefixAcceptanceContinuation.lean.txt",
 "native_prefix_acceptance_continuation/first_compile/harness/compile_new_module.py":"compile_source/harness/compile_new_module.py",
 "native_prefix_acceptance_continuation/first_compile/harness/execution_inputs.json":"compile_source/harness/execution_inputs.json",
 "native_prefix_acceptance_continuation/first_compile/harness/endpoint_plan.json":"compile_source/harness/endpoint_plan.json",
 "native_prefix_acceptance_continuation/first_compile/harness/import_inventory.json":"compile_source/harness/import_inventory.json",
 "native_prefix_acceptance_continuation/first_compile/first_compile_contract.json":"compile_source/first_compile_contract.json",
 "native_prefix_acceptance_continuation/first_compile/source_api_review.json":"compile_source/independent_source_API_review.json"
 };
 for(const r of installation.installed){const f=I.source_files[installMap[r.path]];check("installation.allowed."+r.path,!!f);if(f){eq("installation.hash."+r.path,r.sha256,f.id.sha256);eq("installation.size."+r.path,r.bytes,f.id.bytes);}}
 const expectedCommand=[rootDir+"anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean","-j1","-s262144","-DwarningAsError=true","-o","/tmp/p196_native_prefix_acceptance_continuation_first_compile_staging/PrefixAcceptanceContinuation/attempt_0001/module.olean",sourcePath];
 eq("compile.exact_command",receipt.command,expectedCommand);
 eq("compile.status",receipt.status,"COMPILER_SUCCESS");eq("compile.exit",receipt.returncode,0);
 eq("compile.timeout",receipt.timeout_seconds,60);eq("compile.memory",receipt.virtual_memory_limit_bytes,8589934592);
 check("compile.wall_within_bound",Number.isFinite(receipt.wall_seconds)&&receipt.wall_seconds>0&&receipt.wall_seconds<60);
 check("compile.rss_below_address_space",Number.isInteger(receipt.max_rss_kib)&&receipt.max_rss_kib>0&&receipt.max_rss_kib*1024<8589934592);
 eq("compile.sysroot",receipt.LEAN_SYSROOT,rootDir+"anchored_successor_normalization/toolchain/lean-4.19.0-linux");
 eq("compile.lean_path",receipt.LEAN_PATH,base.slice(0,-1));
 eq("compile.harness",receipt.harness_sha256,plan.harness_sha256);eq("compile.compiler",receipt.compiler_sha256,plan.runtime.compiler_sha256);
 eq("compile.report_harness",report.harness_sha256,plan.harness_sha256);
 eq("compile.report_plan",report.hosted_plan_sha256,I.source_files["operations/plan.json"].id.sha256);
 eq("compile.started_state",started.status,"RUNNING");
 for(const k of Object.keys(started).filter(k=>k!=="status"))eq("started_preserved."+k,started[k],receipt[k]);
 eq("compile.started_hash",report.compile_started_sha256,I.raw_files.compiler_stage_started.id.sha256);
 eq("compile.receipt_hash",report.compile_receipt_sha256,I.raw_files.compiler_stage_receipt.id.sha256);
 eq("compile.log_hash",report.compiler_log_sha256,I.raw_files.compiler_stage_log.id.sha256);
 eq("compile.receipt_log_hash",receipt.compiler_log_sha256,I.raw_files.compiler_stage_log.id.sha256);
 eq("compile.snapshot_hash",report.source_snapshot_sha256,sourceID.sha256);
 eq("compile.workspace_receipt",raw("compiler_workspace_receipt"),raw("compiler_stage_receipt"));
 eq("compile.workspace_log",raw("compiler_workspace_log"),raw("compiler_stage_log"));
 eq("mirror.receipt",mirrors.receipt_sha256,I.raw_files.compiler_stage_receipt.id.sha256);
 const mirrorPaths={
 "source.lean.snapshot":receipt.workspace_attempt+"/source.lean.snapshot",
 "compiler.log":receipt.workspace_attempt+"/compiler.log",
 "receipt.json":receipt.workspace_attempt+"/receipt.json",
 "attempt_object":receipt.workspace_attempt+"/module.olean",
 "installed_object":objectPath
 };
 eq("mirror.exact_names",Object.keys(mirrors.mirrors).sort(),Object.keys(mirrorPaths).sort());
 for(const [k,path] of Object.entries(mirrorPaths)){eq("mirror."+k+".status",mirrors.mirrors[k].status,"MATCH");eq("mirror."+k+".path",mirrors.mirrors[k].path,path);}

 eq("runtime.status",ready.status,"READY_PINNED_TOOLS_ONLY");
 eq("runtime.compiler",ready.lean_sha256,receipt.compiler_sha256);
 eq("runtime.checker",ready.checker_sha256,plan.runtime.checker_sha256);
 eq("runtime.bundle",ready.bundle_sha256,plan.runtime.bundle_sha256);
 eq("runtime.manifest",ready.manifest_sha256,plan.runtime.manifest_sha256);
 eq("runtime.layout_ready",layout.original_ready_sha256,I.raw_files.native_runtime_ready.id.sha256);
 for(const k of ["manifest_sha256","compiler_sha256","checker_sha256"])eq("runtime.layout."+k,layout[k],plan.runtime[k]);
 eq("runtime.version",ready.version_output,"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)");
 eq("runtime.catalogue_failure_preserved",ready.whole_workflow_catalog_failure_preserved,true);
 eq("runtime.catalogue_outcome_not_promoted",ready.repository_catalog_outcome,"failure");
 check("runtime.dynamic_links",ready.dynamic_link_evidence.length===2&&ready.dynamic_link_evidence.every(x=>x.returncode===0));
 eq("runtime.two_original_artifacts",download.completed.map(r=>({artifact_id:r.artifact_id,bytes:r.bytes,sha256:r.sha256,run_id:r.run_id,file_name:r.file_name})),requirements.artifacts);
 for(const [name,d] of Object.entries({ready,layout,download,restored}))for(const k of ["p196_compilations","p196_replays"])eq("precompile."+name+"."+k,d[k],0);
 eq("restoration.no_reconstructed_imports",restored.original_bytes_reconstructed_or_recompiled,false);
 eq("restoration.no_git_payload_requests",restored.git_blob_transport_http_requests,0);
 eq("restoration.no_git_payload_retries",restored.git_blob_transport_http_retries,0);
 for(const k of ["compiler_calls","checker_calls","old_import_compiles","old_import_replays","old_import_pairs_copied"])eq("installation.no_old_or_target_calls."+k,installation[k],0);
 eq("installation.no_prior_live_process",installation.live_owned_proof_processes_before,[]);
 eq("invocation.single_helper",invocation.compile_helper_invocations,1);
 eq("report.single_helper",report.compile_helper_invocations,1);eq("report.single_target_compile",report.new_target_compilations,1);
 eq("report.status",report.status,"COMPILED_ONLY_OFFICIAL_PENDING");
 for(const k of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits"])eq("report.no_other_calls."+k,report[k],0);
 eq("receipt.not_official",receipt.official_replay,false);eq("receipt.not_import_build",receipt.old_import_build,false);
 eq("report.full_pending",report.full_kernel_acceptance,false);
 eq("report.old_input_rows",report.original_protected_paths,71);eq("report.all_input_rows",report.actual_compile_protection_entries,72);
 eq("report.old_input_integrity",report.old_inputs_unchanged,true);
 eq("plan.current_source_compile_ordinal",plan.current_source_compile_ordinal,2);eq("plan.previous_source_compile_count",plan.prior_changed_source_compiler_calls,1);
 eq("prior.original_custody",prior.original_custody_commit,"3494f38448194e0224c5e3f16d5151b38d02fdc8");
 eq("prior.status",priorResult.status,"GENUINE_COMPILER_ERROR_NO_ACCEPTED_TARGET_OBJECT");eq("prior.exit",priorResult.compiler_exit_code,1);
 eq("prior.no_object",priorResult.successful_object,false);eq("prior.no_accepted_endpoints",priorResult.accepted_endpoints,0);
 eq("prior.sorryAx_rejected",priorResult.partial_printed_sorryAx_rejected,true);
 eq("prior.old_intake_closed",priorResult.original_intake_closed,true);
 eq("prior.original_artifact_unread",priorResult.original_artifact_reads,0);
 eq("prior.no_same_failed_source_retry",prior.same_source_retry_authorized,false);
 eq("prior.changed_source",prior.changed_source_sha256,sourceID.sha256);
 eq("prior.changed_source_commit",prior.changed_source_commit,sourcePeer.reviewed_commit);
 eq("prior.old_source",prior.original_source_sha256,priorResult.source_sha256);
 check("prior.material_source_changed",prior.original_source_sha256!==sourceID.sha256);
 eq("prior.evidence_hash",I.source_files["operations/original_failure/failure_verification.json"].id.sha256,prior.files.failure.sha256);
 eq("prior.source_api_retains_failure",sourcePeer.original_failure_verification_sha256,prior.files.failure.sha256);
 eq("prior.operations_retains_failure",peer.original_failure_verification_sha256,prior.files.failure.sha256);
 eq("prior.custody_binding_retained",closed.old_failed_original_intake_closed,true);
 eq("prior.custody_no_replay",closed.old_failed_source_replayed,false);
 const stageTree=Object.fromEntries(I.scoped_trees.decoded.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 eq("custody.role_count",cust.records.length,23);eq("custody.file_count",cust.files.length,20);
 eq("custody.unique_role_count",new Set(cust.records.map(r=>r.role)).size,23);
 eq("custody.end_records",cust.diagnostic_end.file_records,cust.records);
 eq("custody.exact_absent_roles",cust.records.filter(r=>r.status==="ABSENT_FROM_THIS_EXECUTION").map(r=>r.role),["coordinator_failure","restoration_failure","native_runtime_failed"]);
 eq("custody.begin_count",cust.diagnostic_begin.files_planned,23);
 eq("custody.end_count",cust.diagnostic_end.files_exported,20);
 eq("custody.end_total",cust.diagnostic_end.raw_bytes_exported,cust.files.reduce((a,r)=>a+r.bytes,0));
 eq("custody.bounds.per_file",cust.diagnostic_begin.maximum_file_bytes,4194304);
 eq("custody.bounds.total",cust.diagnostic_begin.maximum_total_bytes,16777216);
 eq("custody.chunk",cust.diagnostic_begin.chunk_bytes,3072);
 for(const r of cust.files){
   const record=cust.records.find(x=>x.role===r.role),row=stageTree[r.path.replace(/^decoded\//,"")];
   eq("custody.record."+r.role,record,{path:r.original_path,role:r.role,status:"EXACT_RAW_BYTES",sha256:r.sha256,bytes:r.bytes});
   eq("custody.git_path."+r.role,row?.sha,r.git_blob);eq("custody.git_size."+r.role,row?.size,r.bytes);eq("custody.git_mode."+r.role,row?.mode,"100644");
   if(!r.binary){const f=I.raw_files[r.role];id("custody.body."+r.role,f.raw,r);}
 }
 for(const k of ["original_log_requests","decoder_invocations"])eq("custody.once."+k,cust[k],1);
 eq("custody.artifact_unread",cust.original_artifact_reads,0);eq("custody.intake_closed",cust.original_intake_closed,true);
 eq("custody.decoded_record_only",closed.decoder_status,"PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY");
 // This decodes only the published lossless object carrier, never original stdout frames.
 check("object.carrier_exact_final_LF",carrierRaw.endsWith("\n")&&!carrierRaw.slice(0,-1).includes("\n")&&!carrierRaw.includes("\r"));
 const b64=carrierRaw.slice(0,-1),alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 check("object.base64_grammar",/^[A-Za-z0-9+/]*={0,2}$/.test(b64)&&b64.length%4===0);
 const pad=b64.endsWith("==")?2:b64.endsWith("=")?1:0;
 const bytes=new Uint8Array(b64.length/4*3-pad);let out=0,b64valid=true;
 for(let i=0;i<b64.length;i+=4){
   const a=alphabet.indexOf(b64[i]),b=alphabet.indexOf(b64[i+1]),c=b64[i+2]==="="?0:alphabet.indexOf(b64[i+2]),d=b64[i+3]==="="?0:alphabet.indexOf(b64[i+3]);
   if([a,b,c,d].some(x=>x<0))b64valid=false;
   const v=(a<<18)|(b<<12)|(c<<6)|d;
   if(out<bytes.length)bytes[out++]=(v>>>16)&255;if(out<bytes.length)bytes[out++]=(v>>>8)&255;if(out<bytes.length)bytes[out++]=v&255;
   if(i===b64.length-4&&((pad===2&&(b&15)!==0)||(pad===1&&(c&3)!==0)))b64valid=false;
 }
 check("object.base64_canonical_padding",b64valid&&out===bytes.length);
 const header=H.utf8("blob "+bytes.length+"\0"),gitBytes=new Uint8Array(header.length+bytes.length);gitBytes.set(header);gitBytes.set(bytes,header.length);
 const objectID={sha256:H.digest256(bytes),bytes:bytes.length,git_blob:H.digest1(gitBytes)};
 eq("object.raw_identity",objectID,cfg.object);
 eq("object.magic",String.fromCharCode(...bytes.slice(0,5)),"olean");
 eq("object.receipt_hash",receipt.object_sha256,objectID.sha256);eq("object.receipt_size",receipt.object_bytes,objectID.bytes);
 eq("object.report_hash",report.object_sha256,objectID.sha256);eq("object.report_size",report.object_bytes,objectID.bytes);
 const objectRole=cust.files.find(r=>r.role==="compiler_stage_object");eq("object.custody_raw",{sha256:objectRole.sha256,bytes:objectRole.bytes,git_blob:objectRole.git_blob},objectID);
 const log=raw("compiler_stage_log"),prints=[...log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)].map(x=>({name:x[1],axioms:x[2].split(",").map(a=>a.trim()).filter(Boolean)}));
 eq("axiom_prints.exact_names",prints.map(r=>r.name),endpoints.endpoints);
 eq("axiom_prints.report_names",report.planned_official_endpoints,endpoints.endpoints);
 const expectedAxioms=[["propext","Quot.sound"],["propext","Quot.sound"],["propext","Classical.choice","Quot.sound"],["propext","Classical.choice","Quot.sound"]];
 eq("axiom_prints.exact_four_lists",prints.map(r=>r.axioms),expectedAxioms);
 for(const r of prints)check("axiom_prints.allowed."+r.name,r.axioms.every(a=>endpoints.allowed_axioms.includes(a))&&!r.axioms.includes("sorryAx"));
 check("axiom_prints.complete_log",log.replace(/'([^']+)' depends on axioms: \[([^\]]*)\]/g,"").trim()==="");
 check("axiom_prints.no_diagnostic_error",!/\berror:|\bsorryAx\b/.test(log));
 eq("axiom_prints.primary",p.axioms_printed_during_compilation,prints);
 const helperFirst=JSON.parse(raw("compile_helper_log").split("\n")[0]);
 for(const [k,v] of Object.entries(receipt))eq("helper_stdout_receipt."+k,helperFirst[k],v);
 eq("helper_stdout_mirrors",helperFirst.mirrors,mirrors.mirrors);
 for(const [k,v] of Object.entries({source_sha256:sourceID.sha256,source_bytes:sourceID.bytes,object_sha256:objectID.sha256,object_bytes:objectID.bytes,compile_receipt_sha256:I.raw_files.compiler_stage_receipt.id.sha256,returncode:0,wall_seconds:receipt.wall_seconds,accepted_imports:30,closure:31,protected_inputs:71,actual_protections:72,full_kernel_acceptance:false,original_intake_closed:true,original_artifact_reads:0}))eq("primary.correspondence."+k,p[k],v);
 eq("primary.math_source",p.mathematical_source_commit,sourcePeer.reviewed_commit);
 for(const [k,v] of Object.entries(I.review_constraints))if(typeof v==="number")eq("reviewer_zero_calls."+k,v,0);
 return {schema:"p196-prefix-boolean-repair1-independent-strict-validation-v1",all_checks_pass:checks.every(c=>c.pass),check_count:checks.length,
 counts:{accepted_imports:30,complete_closure:31,prior_inputs:71,actual_protections:72,raw_roles:20,unique_raw_bodies:new Set(cust.files.map(r=>r.git_blob)).size,endpoint_count:4},
 object:objectID,ordered_compiler_axioms:prints,checks,
 limitations:{official_replay_pending:true,fresh_imported_axiom_audit_pending:true,full_kernel_acceptance:false,actual_pool_allocation_not_proven:true,actual_python_trace_not_proven:true,whole_native_encoder_not_claimed:true,P196:"UNRESOLVED"},
 no_new_original_reads:true,no_subject_or_proof_calls:true};
};
