function reviewPrivate38SavedSuccess(I,H) {
 const checks=[],check=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 const eq=(a,b)=>H.canon(a)===H.canon(b),parse=JSON.parse;
 const ctx=parse(I.current_context),prior=parse(I.reviewed_context),rec=parse(I.projection_receipt),pins=parse(I.active_pins),inactive=parse(I.inactive_pins),control=parse(I.control_review),sr=parse(I.source_review);
 const run=parse(I.original_files[ctx.paths.run]),ex=parse(I.original_files[ctx.paths.export_manifest]),terminal=parse(I.native_metadata["TERMINAL_RUN.json"]),jobs=parse(I.native_metadata["TERMINAL_JOBS.json"]).jobs;
 const finalReport=parse(I.final_files["ROOT_ORIGINAL_VERIFIER_REPORT.json"]),ledger=parse(I.final_files["ORIGINAL_ACQUISITION_LEDGER.json"]),invocation=parse(I.final_files["ROOT_VERIFIER_INVOCATION_RECEIPT.json"]),adapterAuth=parse(I.final_files["ROOT_ADAPTER_REVIEW_AUTHENTICATION.json"]),adapter=parse(I.adapter_review);
 const object=I.object_report.object,expectedIdentity={head:"128e14868ce5405bd0b506b3c0464b19dc957dbb",run_id:52128478750,job_id:161189497506,attempt:1,workflow_id:470455938};
 const pinMatches=(body,p)=>{const f=H.fingerprint(body);return ["bytes","sha256","git_blob_sha1"].every(k=>f[k]===p[k]);};
 const scope={accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3};
 const nativeModule=ctx.endpoint.module,endpoint=ctx.endpoint.endpoint,objectRelative=ctx.paths.object.slice((ctx.prefix+"objects/").length);
 check("actual_context_identity",Object.entries(expectedIdentity).every(([k,v])=>ctx.actual[k]===v));
 check("terminal_run_identity_success",terminal.id===expectedIdentity.run_id&&terminal.head_sha===expectedIdentity.head&&terminal.run_attempt===1&&terminal.workflow_id===expectedIdentity.workflow_id&&terminal.status==="completed"&&terminal.conclusion==="success"&&terminal.head_branch===ctx.branch&&terminal.path===ctx.workflow);
 check("single_terminal_job",jobs.length===1&&jobs[0].id===expectedIdentity.job_id&&jobs[0].run_id===expectedIdentity.run_id&&jobs[0].head_sha===expectedIdentity.head&&jobs[0].run_attempt===1&&jobs[0].status==="completed"&&jobs[0].conclusion==="success");
 check("all_saved_job_steps_success",jobs[0].steps.every(x=>x.status==="completed"&&x.conclusion==="success"),{count:jobs[0].steps.length});
 check("whole_saved_job_log",pinMatches(I.original_log,ctx.actual.original_log_binding));
 check("saved_log_acquisition_provenance",ctx.actual.original_log_binding.acquisition_owner==="root"&&ctx.actual.original_log_binding.original_acquisitions===1);
 const contextExceptions=new Set(["status","actual","authority","qualifications","preparation_history","current_pending_bindings"]);
 check("reviewed_context_operative_fields_retained",Object.keys(prior).filter(k=>!contextExceptions.has(k)).every(k=>eq(prior[k],ctx[k])));
 check("current_source_authorities_retained",eq(ctx.authority.current_source_review,prior.authority.current_source_review)&&eq(ctx.authority.root_source_authentication,prior.authority.root_source_authentication)&&eq(ctx.authority.supplier_native_admission,prior.authority.supplier_native_admission));
 check("actual_context_genuine_review",pinMatches(I.context_review,ctx.authority.current_original_DATA_review)&&ctx.authority.current_original_DATA_review.commit==="69b1a6a4e0dc319b5ce196f8f04d12799de6b9d8");
 check("active_pins_exact",pinMatches(I.active_pins,ctx.actual.active_pins_binding)&&H.fingerprint(I.active_pins).sha256===run.pins_sha256);
 check("current_controls_exact",pinMatches(I.control_review,ctx.actual.control_review_binding)&&ctx.actual.control_review_binding.review_commit==="6eef3f9d5acaf0a5cd257482243ac70718ff98de");
 check("current_control_status_and_scope",control.status==="PASS_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY59_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(control.approved_scope,scope)&&eq(control.approved_limits,ctx.limits));
 check("current_controls_bind_candidate",control.candidate.commit==="3e7330ade7f1a07ede763cac829b66f7b972cde5"&&control.candidate.root===ctx.candidate_root);
 check("active_gate_scope_fence_route",pins.enabled===true&&pins.native_task_fence===1&&eq(pins.new_scope,scope)&&pins.proposed_branch===ctx.branch&&pins.proposed_workflow===ctx.workflow);
 const activeExceptions=new Set(["enabled","activation_blockers","control_review","files"]);
 check("only_reviewed_activation_fields_changed",Object.keys(inactive).filter(k=>!activeExceptions.has(k)).every(k=>eq(pins[k],inactive[k])));
 check("approved_immutable_map_retained",Object.entries(control.approved_immutable_input_sha256).every(([p,s])=>pins.files[p]===s),{count:Object.keys(control.approved_immutable_input_sha256).length});
 check("approved_code_map_retained",Object.entries(control.approved_code_sha256).every(([p,s])=>pins.files[p]===s),{count:Object.keys(control.approved_code_sha256).length});
 check("actual_control_carrier_hash",pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===H.fingerprint(I.control_review).sha256&&pins.files["INDEPENDENT_CONTROL_REVIEW.json"]===pins.control_review.sha256);
 check("scope_status_single_target",run.status==="passed"&&eq(run.scope,scope)&&run.targets.length===1&&run.targets[0].module===nativeModule&&run.targets[0].status==="passed");
 check("exact_native_launch_count",run.native_processes_started===3&&run.native_launch_attempts===3&&run.old_source_compilations===0&&run.old_replays===0&&run.version_probes===0);
 check("no_canonical_updates",run.canonical_key_updates===0&&run.canonical_activation===false&&run.targets[0].trace_sha256===null&&run.targets[0].canonical_replay_key===null);
 check("exact_nine_original_projection",rec.file_count===9&&rec.files.length===9&&rec.missing_files.length===0&&rec.recorded_job_status==="success"&&rec.projection_schema==="p196-evidence-gzip-base64-v1");
 check("actual_custody_raw_commit",I.custody_raw.sha==="5c25024252ead3a2cbae4accf67ea56b7c188874"&&I.custody_raw.tree.sha==="7b5b650c66b8e9e889231e331444e37c0590780b"&&I.custody_raw.parents.length===1&&I.custody_raw.parents[0].sha==="a8a8c2927e94ce210f11a053a6a23ba5e9b5900a");
 check("actual_custody_tree_complete",I.custody_tree.truncated===false&&I.custody_tree.sha==="d7b4f61b0a0a8e5c69bfd8d676d9a14bccc290ee");
 for(const row of rec.files){
  const actual=I.custody_tree.tree.find(x=>x.path===row.path&&x.type==="blob");
  check("custody_identity:"+row.path,!!actual&&actual.mode==="100644"&&actual.size===row.bytes&&actual.sha===row.git_blob_sha1);
  check("original_mode:"+row.path,row.original_zip_mode===420&&row.original_permission_mode===420&&row.original_zip_mode_raw===33188);
  if(row.path===ctx.paths.object)check("complete_object_identity",["bytes","sha256","git_blob_sha1","crc32"].every(k=>object[k]===row[k]));
  else{const body=I.original_files[row.path];check("selected_text_identity:"+row.path,typeof body==="string"&&pinMatches(body,row)&&savedCRC32(H.utf8(body))===row.crc32);}
 }
 check("independent_object_read_complete",I.object_report.status==="PASS_COMPLETE_SAVED_PRIVATE38_OBJECT_BYTES"&&I.object_report.count===17&&I.object_report.failed.length===0&&I.object_report.checks.every(x=>x.pass)&&object.bytes===10757200&&object.sha256==="f84844a03b7d6be4e973f1aebb18c2bad9cea0676b5d26453bbf2b5e40efa988"&&object.git_blob_sha1==="793921cfcf0a3a7c448d031d1275235801e87a2e");
 const completed=I.raw_projection.complete;
 check("raw_projection_frame_complete",I.raw_projection.record_count===174&&eq(I.raw_projection.counts,{file:9,chunk:164,complete:1})&&completed.transport_complete===true&&completed.all_expected_members_present===true&&completed.missing_files.length===0);
 check("recorded_archive_metadata_exact",eq(completed.original_inner_archive,rec.original_inner_archive)&&completed.raw_bytes===rec.raw_bytes&&completed.compressed_bytes===rec.compressed_bytes);
 for(const row of rec.files){const fr=I.raw_projection.file_records.find(x=>x.path===row.path),cr=completed.files.find(x=>x.path===row.path);const keys=["path","bytes","sha256","crc32","original_zip_mode","original_zip_mode_raw","original_permission_mode"];check("raw_file_descriptor:"+row.path,!!fr&&!!cr&&keys.every(k=>fr[k]===row[k]&&cr[k]===row[k]));
  const chunks=I.raw_projection.chunk_descriptors.filter(x=>x.path===row.path).sort((a,b)=>a.index-b.index);let off=0,valid=chunks.length===fr.chunks;for(let i=0;i<chunks.length;i++){valid=valid&&chunks[i].index===i&&chunks[i].offset===off&&chunks[i].bytes>0;off+=chunks[i].bytes;}check("raw_compressed_descriptor_coverage:"+row.path,valid&&off===fr.compressed_bytes);
 }

 const contract=parse(I.input_contract),logContract=contract.diagnostic_success_log_contract;
 const expectedAxiomLine="'"+endpoint+"' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n";
 const compileLog=I.original_files[ctx.prefix+"evidence/"+run.stages[0].log],replayLog=I.original_files[ctx.prefix+"evidence/"+run.stages[1].log],auditLog=I.original_files[ctx.prefix+"evidence/"+run.stages[2].log];
 check("exact_compile_markers_resource_and_axioms",logContract.compile_markers.length===50&&compileLog===logContract.exact_resource_line+logContract.compile_markers.join("")+expectedAxiomLine);
 check("exact_replay_resource_and_empty_output",replayLog===logContract.exact_resource_line);
 check("exact_full_audit_resource_and_axioms",auditLog===logContract.exact_resource_line+expectedAxiomLine);
 check("no_error_warning_or_sorry_axiom",![compileLog,replayLog,auditLog].some(t=>/\berror:|\bwarning:|\bsorryAx\b/.test(t)));
 check("exact_endpoint_axioms",eq(ctx.allowed_axioms,["propext","Classical.choice","Quot.sound"])&&eq(run.targets[0].endpoint_axioms,{[endpoint]:ctx.allowed_axioms}));
 const resource=JSON.parse(logContract.exact_resource_line.slice("P196_CASE59_NATIVE_LIMITS ".length));
 check("measured_resource_contract",eq(resource.observed_child_limits,{cpu_seconds:[300,300],cpus:1,memory_bytes:[8589934592,8589934592],stack_bytes:[67108864,67108864]})&&resource.parent_wall_timeout_seconds===300);
 check("three_sequential_stages",run.stages.length===3&&eq(run.stages.map(s=>s.stage),ctx.stage_order)&&eq(ctx.stage_order,["compile","official_replay","imported_audit"]));
 const nativeBase="/home/runner/work/_temp/"+ctx.prefix,sourceRel=nativeModule.replace(/\./g,"/")+".lean",auditRel=ctx.paths.audit.slice((ctx.prefix+"lean/").length);
 const commands=[
 [ctx.compiler,...ctx.flags,"-o",nativeBase+"objects/"+objectRelative,sourceRel],
 [ctx.checker,nativeModule],
 [ctx.compiler,...ctx.flags,auditRel]
 ];
 for(let i=0;i<run.stages.length;i++){
  const s=run.stages[i],p=s.postcheck,log=I.original_files[ctx.prefix+"evidence/"+s.log];
  check("native_stage:"+s.stage,s.module===nativeModule&&s.status==="passed"&&s.returncode===0&&Number.isFinite(s.seconds)&&s.seconds>0&&s.seconds<300);
  check("exact_command:"+s.stage,eq(s.command,commands[i])&&s.cwd===nativeBase+"lean");
  check("whole_stage_log:"+s.stage,H.fingerprint(log).sha256===s.log_sha256&&run.diagnostic_log_validation.logs[s.stage].sha256===s.log_sha256&&run.diagnostic_log_validation.logs[s.stage].bytes===H.fingerprint(log).bytes);
  check("accepted_inputs_postcheck:"+s.stage,p.status==="passed"&&p.accepted_import_count===59&&p.actual_link_count===59&&eq(p.restored_objects,{status:"passed",count:59})&&p.failures.length===0&&p.mode_failures.length===0);
  check("same_new_object_postcheck:"+s.stage,eq(p.new_object_hashes,{[objectRelative]:object.sha256}));
  check("same_runtime_postcheck:"+s.stage,eq(p.runtime,run.runtime_inventory_before_native)&&p.runtime.status==="passed"&&p.runtime.actual_entries===5151&&p.runtime.declared_records===5145&&p.runtime.declared_regular_files===4672&&p.runtime.expected_records_sha256===ctx.runtime_records_sha256&&p.runtime.actual_records_sha256===ctx.runtime_records_sha256&&p.runtime.manifest_sha256===ctx.runtime_manifest_identity.sha256&&p.runtime.missing.length===0&&p.runtime.extra.length===0&&p.runtime.changed.length===0);
 }
 check("final_postcheck_same",eq(run.latest_postcheck,run.stages[2].postcheck));
 check("diagnostic_receipt_complete",run.diagnostic_log_validation.status==="passed"&&run.diagnostic_log_validation.measured_resource_receipts===3&&run.diagnostic_log_validation.compile_markers===50&&run.diagnostic_log_validation.official_replay_remainder_bytes===0&&run.diagnostic_log_validation.original_log_bytes_unchanged===true);
 check("exact_accepted_snapshot",run.accepted_import_count===59&&Object.keys(run.accepted_import_snapshot).length===59&&eq(run.accepted_import_snapshot,ctx.expected_snapshot)&&Object.keys(run.accepted_import_links).length===59);
 for(const [path,sha] of Object.entries(ctx.expected_snapshot)){
  const link=run.accepted_import_links[path];
  check("same_restored_input:"+path,run.accepted_import_snapshot[path]===sha&&!!link&&link.object_sha256===sha&&link.target===nativeBase.slice(0,-1)+"-imports/"+path);
 }
 check("runtime_contract_exact",eq(run.runtime,ctx.runtime));
 check("historical_unknown_runtime_fields_preserved",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true);
 check("isolated_project_roots",run.lean_path===nativeBase+"objects"&&eq(run.project_lean_roots,[nativeBase+"objects"]));
 check("full_source_exact_approved_body",I.original_files[ctx.paths.source]===I.approved_source&&H.fingerprint(I.approved_source).sha256===ctx.endpoint.source_sha256&&run.targets[0].source_sha256===ctx.endpoint.source_sha256);
 check("full_audit_exact_approved_body",I.original_files[ctx.paths.audit]===I.approved_audit&&H.fingerprint(I.approved_audit).sha256===ctx.endpoint.audit_sha256&&run.targets[0].audit_sha256===ctx.endpoint.audit_sha256);
 check("full_original_telescope_counts",ctx.endpoint.explicit_arguments===17&&ctx.endpoint.proof_premises===14&&ctx.endpoint.conclusion_implications===5&&eq(ctx.endpoint.additional_public_premises,[])&&control.original_binders===17&&control.original_premises===14&&control.conclusion_implications===5&&eq(control.additional_public_premises,[]));
 check("complete_source_literal_type",ctx.endpoint.literal_type===sr.complete_source_type&&ctx.endpoint.literal_type===control.complete_source_type&&I.approved_source.includes(ctx.endpoint.literal_type)&&H.fingerprint(ctx.endpoint.literal_type).sha256===ctx.endpoint.literal_type_sha256);
 check("complete_audit_literal_type",ctx.endpoint.audit_literal_type===sr.complete_literal_audit_type&&ctx.endpoint.audit_literal_type===control.complete_literal_audit_type&&I.approved_audit.includes(ctx.endpoint.audit_literal_type)&&H.fingerprint(ctx.endpoint.audit_literal_type).sha256===ctx.endpoint.audit_literal_type_sha256);
 check("same_complete_graph",eq(run.source_graph,ctx.expected_graph));
 const graph=run.source_graph,projectEdges=Object.values(graph).flat().filter(x=>x.startsWith("P196.")).length,stdEdges=Object.values(graph).flat().filter(x=>!x.startsWith("P196.")).length;
 check("actual_source_graph_counts",Object.keys(graph).length===60&&projectEdges===97&&stdEdges===5&&Object.values(graph).flat().filter(x=>!x.startsWith("P196.")).every(x=>x==="Std"));
 const reached=new Set(),visit=m=>{if(reached.has(m))return;reached.add(m);for(const d of graph[m]||[])if(d.startsWith("P196."))visit(d);};visit(nativeModule);
 check("full_target_graph_reachable",reached.size===60&&[...reached].every(m=>Object.prototype.hasOwnProperty.call(graph,m)));

 const omissions=new Set(ctx.export_omission_expectation),exportOmissions=ex.omitted_regular_files.map(x=>x.path).sort();
 check("exact_ten_export_omissions",omissions.size===10&&eq(exportOmissions,[...omissions].sort())&&ex.omitted_regular_files.every(x=>x.reason==="not_the_new_object"&&!Object.prototype.hasOwnProperty.call(ex.members,x.path)));
 check("single_exported_new_object",eq(ex.allowed_new_objects,[ctx.paths.object])&&eq(Object.keys(ex.members).filter(p=>p.endsWith(".olean")),[ctx.paths.object])&&!Object.prototype.hasOwnProperty.call(ex.members,ctx.paths.trace));
 check("export_scope_flags",ex.job_status==="success"&&ex.old_import_roots_exported===false&&ex.provider_cache_exported===false&&ex.runtime_binary_archive_exported===false);
 const expectedBootstrap=new Set(["gate_pins.json",...Object.keys(pins.files)].map(p=>ctx.bootstrap+p).filter(p=>!omissions.has(p)));
 const actualBootstrap=Object.keys(ex.members).filter(p=>p.startsWith(ctx.bootstrap));
 check("complete_current_bootstrap_manifest_paths",expectedBootstrap.size===5209&&actualBootstrap.length===5209&&actualBootstrap.every(p=>expectedBootstrap.has(p)));
 const mismatches=[];
 for(const [p,sha] of Object.entries(pins.files)){const path=ctx.bootstrap+p;if(omissions.has(path))continue;if(ex.members[path]?.sha256!==sha)mismatches.push(path);}
 check("complete_current_bootstrap_sha_bindings",mismatches.length===0,{checked:Object.keys(pins.files).length-omissions.size,failures:mismatches});
 check("active_pins_exported_exact",ex.members[ctx.bootstrap+"gate_pins.json"]?.sha256===H.fingerprint(I.active_pins).sha256&&ex.members[ctx.bootstrap+"gate_pins.json"]?.bytes===H.fingerprint(I.active_pins).bytes);
 for(const row of rec.files.filter(x=>x.path!==ctx.paths.export_manifest))check("selected_export_member:"+row.path,ex.members[row.path]?.bytes===row.bytes&&ex.members[row.path]?.sha256===row.sha256);
 check("manifest_self_not_recursively_hashed",!Object.prototype.hasOwnProperty.call(ex.members,ctx.paths.export_manifest));
 check("same_runtime_manifest_export",eq(ex.members["runtime-evidence/runtime_manifest.json"],{bytes:ctx.runtime_manifest_identity.bytes,sha256:ctx.runtime_manifest_identity.sha256}));
 check("same_accepted_manifest_export",ex.members[ctx.prefix+"evidence/imports/accepted_imports.json"]?.sha256===ctx.accepted_imports_sha256);
 check("same_intake_export",ex.members[ctx.prefix+"evidence/imports/intake.json"]?.sha256===run.intake_sha256);
 check("bootstrap_original_receipt",eq(parse(I.original_files[ctx.paths.bootstrap_log]),{status:"preflight_passed",scope,native_processes_started:0}));
 check("root_completed_report_identity",H.fingerprint(I.final_files["ROOT_ORIGINAL_VERIFIER_REPORT.json"]).sha256==="44db15b3860ca01888448c428821044caf61c30fc8a23d3d26e927fd053fce67");
 check("root_complete_15946_predicate_report",finalReport.status==="PASS_CASE59_ORIGINAL_DATA_FOR_ROOT_ADMISSION_REVIEW"&&finalReport.check_count===15946&&finalReport.checks.length===15946&&finalReport.failed.length===0&&finalReport.checks.every(x=>x.passed===true));
 check("root_report_same_actual_identity",eq(finalReport.actual,expectedIdentity)&&finalReport.candidate===ctx.candidate&&eq(finalReport.scope,scope));
 check("root_report_same_complete_projection",eq(finalReport.projection,rec)&&eq(finalReport.new_object,rec.files.find(x=>x.path===ctx.paths.object)));
 check("root_report_exact_original_full_types",finalReport.full_source_type===ctx.endpoint.literal_type&&finalReport.full_literal_audit_type===ctx.endpoint.audit_literal_type&&finalReport.public_telescope===ctx.endpoint.public_telescope&&finalReport.original_binders===17&&finalReport.original_premises===14&&finalReport.conclusion_implications===5);
 check("root_report_same_source_graph",eq(finalReport.source_graph,run.source_graph));
 check("root_report_same_stage_data",finalReport.stages.length===3&&finalReport.stages.every((s,i)=>s.stage===run.stages[i].stage&&s.seconds===run.stages[i].seconds&&eq(s.command,run.stages[i].command)&&s.cwd===run.stages[i].cwd&&s.log_identity.sha256===run.stages[i].log_sha256));
 check("root_report_serialization_preserves_all_nine",finalReport.serialization.complete_predicate_report===true&&finalReport.serialization.omitted_payload_field==="decoded_files"&&finalReport.serialization.originals_commit==="5c25024252ead3a2cbae4accf67ea56b7c188874"&&eq(finalReport.serialization.files,rec.files)&&finalReport.serialization.binary_bounded_carrier_commit==="5ce34c390669f6888be1a514bd7dd7bb5579e2dc");
 check("no_invented_archive_or_canonical_data",finalReport.archive_full_inflation_claimed===false&&finalReport.trace===null&&finalReport.canonical_replay_key===null&&finalReport.native_acceptance===false);
 check("genuine_adapter_review_identity",H.fingerprint(I.adapter_review).sha256==="44b1d7415543d2cb738e990708d1c50319c1199ef71c87b1584bd0421e164f42"&&adapter.status==="PASS_STATIC_EXACT_SAVED_PROJECTION_ADAPTER_WITH_BOUND_CALLER_PRECONDITIONS"&&adapter.candidate.commit==="9be6d66b8a51e09927366b01cf0f5a18f6c8e2e0");
 check("root_authenticates_exact_adapter_review",pinMatches(I.adapter_review,adapterAuth.review)&&pinMatches(I.adapter_readback,adapterAuth.readback)&&adapterAuth.review_commit==="48743bc8453fa0c843fb31feaf10fce1fd4a957b"&&adapterAuth.readback_commit==="cff073dbbb96d19837dc5331d8d3973353e41d53"&&adapterAuth.static_checks===20&&adapterAuth.static_checks_all_passed===true);
 check("root_exact_adapter_and_bindings",eq(adapterAuth.adapter,adapter.adapter)&&eq(invocation.caller_preconditions.adapter,adapter.adapter)&&["bytes","sha256","git_blob_sha1","mode"].every(k=>adapterAuth.frozen_bindings[k]===adapter.fixed_bindings[k]&&invocation.frozen_bindings[k]===adapter.fixed_bindings[k]));
 check("exact_hash_helper_precondition",pinMatches(I.hash_helper_source,adapterAuth.actual_helper_fingerprint)&&eq(adapterAuth.actual_helper_fingerprint,invocation.caller_preconditions.hash_helper_binding)&&invocation.caller_preconditions.hash_helper_source_exact===true&&adapterAuth.complete_helper_and_frozen_bindings_match===true);
 check("unchanged_verifier_recovery",pinMatches(I.unchanged_verifier,invocation.initial_incomplete_attempt.unchanged_verifier)&&invocation.recovery.unchanged_verifier_sha256==="beae7f50665f736b5616caa95c09faa2e4a71a5b4ddc6759f332ddb7d4827bc8"&&invocation.source_verifier_codec_unchanged===true);
 check("initial_adapter_failure_retained",eq(invocation.initial_incomplete_attempt,parse(I.native_metadata["ROOT_ADAPTER_INITIAL_FAILURE.json"]))&&invocation.initial_incomplete_attempt.error==="TypeError: C.compactUTF8 is not a function");
 check("truthful_two_verifier_attempts",invocation.verifier_attempts===2&&invocation.completed_attempt===2&&invocation.completed_verifier_invocations===1&&invocation.failed_verifier_invocations===1&&invocation.check_count===15946&&invocation.failed===0);
 check("exact_one_original_and_one_decoder",invocation.total_original_log_requests===1&&invocation.total_artifact_requests===0&&invocation.total_compact_decoder_invocations===1&&invocation.recovery.cached_projection_returns===1&&invocation.recovery.compact_decoder_invocations===0&&invocation.recovery.original_provider_requests===0&&invocation.recovery.native_processes===0&&invocation.project_native_processes_added===0);
 check("closed_ledger_same_actual_identity",ledger.status==="CLOSED_ONE_DECODER_VERIFIER_RECOVERY_COMPLETED"&&Object.entries(expectedIdentity).every(([k,v])=>ledger[k]===v)&&ledger.fence===1&&ledger.original_intake_owner==="Root64");
 check("closed_ledger_exact_accounting",ledger.original_log.used===1&&ledger.original_log.status==="CLOSED_DURABLE_WHOLE_ORIGINAL"&&ledger.original_artifact.used===0&&ledger.original_artifact.status==="UNREQUESTED"&&ledger.decoder_invocations===1&&ledger.success_verifier_invocations===2&&ledger.success_verifier_completed_invocations===1&&ledger.success_verifier_failed_invocations===1&&ledger.cached_projection_retrievals===1&&ledger.recovery_compact_decoder_invocations===0);
 check("ledger_whole_log_binding",pinMatches(I.original_log,ledger.original_log.binding)&&ledger.original_log.custody_commit==="a8a8c2927e94ce210f11a053a6a23ba5e9b5900a"&&ledger.saved_projection_commit==="5c25024252ead3a2cbae4accf67ea56b7c188874");
 check("adapter_auth_ledger_exact",eq(adapterAuth.verifier_invocation_accounting,ledger));
 const artifact=parse(I.final_files["ACTUAL_ARTIFACT_METADATA.json"]).artifacts;
 check("metadata_only_artifact_same_run",artifact.length===1&&artifact[0].id===17983417828&&artifact[0].workflow_run.id===expectedIdentity.run_id&&artifact[0].workflow_run.head_sha===expectedIdentity.head&&ledger.original_artifact.used===0);
 checks.sort((a,b)=>a.name<b.name?-1:a.name>b.name?1:0);
 const failed=checks.filter(x=>!x.pass);
 return{schema:1,status:failed.length?"FAIL_PRIVATE38_SAVED_SUCCESS_INDEPENDENT_DATA":"PASS_PRIVATE38_SAVED_SUCCESS_INDEPENDENT_DATA",count:checks.length,failed,checks,actual:expectedIdentity,scope,graph:{nodes:60,project_edges:97,Std_edges:5},new_object:object,root_report_checks_authenticated:15946,root_verifier_reexecutions:0,compact_decoder_invocations:0,original_provider_requests:0,native_processes:0,full_archive_digest_recomputed:false};
}
