function verifyOwnerStringCompileFailure(files,H) {
  const checks=[];
  const check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const J=p=>JSON.parse(files[p]);
  const fp=p=>H.fingerprint(files[p]);
  const recipe=J("DATA_INPUT_RECIPE.json");
  for(const r of recipe.inputs) {
    const got=fp(r.path);
    check("input.identity."+r.path,["bytes","sha256","git_blob_sha1","mode"].every(k=>got[k]===r[k]));
  }
  check("input.count",recipe.inputs.length===30);
  const E=J("prior/CURRENT_ORIGINAL_CONTEXT.json");
  const prior=J("prior/INDEPENDENT_ORIGINAL_CONTEXT_REVIEW.json");
  const active=J("active/gate_pins.json"),disabled=J("prior/DISABLED_GATE_PINS.json");
  const controls=J("prior/INDEPENDENT_CONTROL_REVIEW.json");
  const actual={head:"5270d66f6eff80d7a895d0bab94c5832825275ec",run_id:52145942551,job_id:161245477556,attempt:1,workflow_id:470593442};
  const custody="846710532f9f142df31677aa6d4803ac4ec3befe";
  const root="research/checkpoints/f86-twentieth60-owner-string-compile-failure-original-20261225";
  const packet=J("git/packet.json"),commit=J("git/original_commit.json"),logCommit=J("git/log_commit.json"),activeCommit=J("git/active_commit.json");
  check("git.custody.commit",commit.sha===custody&&commit.tree.sha==="b222f841f2d447f148169f86041a412ef4f373cf"&&eq(commit.parents.map(x=>x.sha),["8e421469f7eecefd76770e4b00b23b003ba36378"]));
  check("git.log.two_parents",logCommit.sha==="8e421469f7eecefd76770e4b00b23b003ba36378"&&eq(logCommit.parents.map(x=>x.sha),[actual.head,"224766bdce9d4b9fc95826d2c533c50c293c302e"]));
  check("git.active.commit",activeCommit.sha===actual.head&&activeCommit.tree.sha==="abc5f2788a12c414c23693782671e1737c04cc96"&&eq(activeCommit.parents.map(x=>x.sha),["9212157f7e0ebe781ed84ee3772c3f085cb2c452"]));
  const leaf=packet.tree.filter(x=>x.type==="blob");
  check("git.custody.packet",packet.sha==="4d9f9306ca7c844c796c174171c497e86fc27e7d"&&packet.truncated===false&&leaf.length===12);
  for(const r of leaf) {
    const got=fp("original/"+r.path);
    check("git.custody.leaf."+r.path,got.bytes===r.size&&got.git_blob_sha1===r.sha&&got.mode===r.mode);
  }
  const computed=H.buildGitTree(leaf.map(x=>({path:x.path,mode:x.mode,bytes:x.size,git_blob_sha1:x.sha})),H);
  check("git.custody.recomputed_tree",computed.sha===packet.sha);
  const rootTree=J("git/original_root.json"),research=J("git/research.json"),checkpoints=J("git/checkpoints.json");
  const join=(tree,path,sha)=>tree.tree.some(r=>r.path===path&&r.type==="tree"&&r.sha===sha);
  check("git.path.root_research",rootTree.sha===commit.tree.sha&&join(rootTree,"research",research.sha));
  check("git.path.research_checkpoints",join(research,"checkpoints",checkpoints.sha));
  check("git.path.packet",join(checkpoints,root.split("/").at(-1),packet.sha));
  const run=J("original/"+E.paths.run);
  const manifest=J("original/"+E.paths.export_manifest);
  const receipt=J("original/ORIGINAL_PROJECTION_RECEIPT.json");
  const intake=J("original/ROOT_ORIGINAL_FAILURE_INTAKE.json"),boundary=J("original/ROOT_FAILURE_BOUNDARY.json");
  const terminal=J("original/ACTUAL_TERMINAL_RUN_METADATA.json"),jobs=J("original/ACTUAL_TERMINAL_JOB_METADATA.json");
  const job=jobs.jobs[0],ledger=intake.ledger;
  check("actual.same_intake_identity",eq(intake.actual,actual)&&eq(boundary.actual,actual));
  check("actual.run_identity",terminal.id===actual.run_id&&terminal.head_sha===actual.head&&terminal.run_attempt===1&&terminal.workflow_id===actual.workflow_id&&terminal.head_branch===E.branch);
  check("actual.job_identity",jobs.total_count===1&&jobs.jobs.length===1&&job.id===actual.job_id&&job.run_id===actual.run_id&&job.head_sha===actual.head&&job.run_attempt===1&&job.head_branch===E.branch);
  check("actual.terminal_failure",terminal.status==="completed"&&terminal.conclusion==="failure"&&job.status==="completed"&&job.conclusion==="failure");
  for(const [number,outcome] of [[3,"success"],[4,"success"],[5,"failure"],[6,"success"],[7,"success"]]) {
    const s=job.steps.find(x=>x.number===number);
    check("actual.step."+number,s&&s.status==="completed"&&s.conclusion===outcome,s?{name:s.name,outcome:s.conclusion}:null);
  }
  const restored=JSON.parse(JSON.stringify(active));
  restored.enabled=disabled.enabled;restored.control_review.sha256=disabled.control_review.sha256;
  restored.activation_blockers=disabled.activation_blockers;
  restored.files["INDEPENDENT_CONTROL_REVIEW.json"]=disabled.files["INDEPENDENT_CONTROL_REVIEW.json"];
  check("activation.exact_four_changes",eq(restored,disabled));
  check("activation.enabled",disabled.enabled===false&&active.enabled===true&&active.activation_blockers.length===0);
  const controlsFp=fp("prior/INDEPENDENT_CONTROL_REVIEW.json");
  check("activation.genuine_controls",controlsFp.bytes===884558&&controlsFp.sha256==="889fcb43a9b7ab68a5be9c6acece6588c490e2ce95d5d66fc1fa0a4e30bd3a89"&&active.control_review.sha256===controlsFp.sha256&&active.files["INDEPENDENT_CONTROL_REVIEW.json"]===controlsFp.sha256);
  check("activation.active_pin_identity",fp("active/gate_pins.json").sha256==="05828249387d1fbbf544c85682151952477a2034fec2424861dbc05ec7df9df0"&&run.pins_sha256===fp("active/gate_pins.json").sha256);
  check("activation.route_scope",active.proposed_branch===E.branch&&eq(active.new_scope,E.scope)&&active.native_task==="p196-r64-fourteen-three-nine-seven-twentieth-owner-string-native-60-1-1"&&active.native_task_fence===1);
  check("activation.controller_exact",active.code_sha256["run_gate.py"]===fp("prior/run_gate.py").sha256&&fp("prior/run_gate.py").sha256==="1e93266fd65e57efdaf9db1679408a43eb0504210ac96069422b3570059f5c58");
  check("activation.workflow_exact",active.files["WORKFLOW.yml"]===fp("prior/WORKFLOW.yml").sha256&&fp("prior/WORKFLOW.yml").sha256==="66a8b11c214496b9397df85ab4958f5f32c8042e6ed41c393cfab2ce01e9838d");
  check("prior.context_authority",prior.status==="PASS_TWENTIETH60_OWNER_STRING_RETRY_ORIGINAL_CONTEXT_REVIEW_INACTIVE"&&Array.isArray(prior.static_verification.failed)&&prior.static_verification.failed.length===0);
  check("prior.context_actual_was_null",Object.values(E.actual).every(v=>v===null));
  check("prior.first_attempt_closed",prior.first_attempt.server_status==="failed"&&prior.first_attempt.result_event===10910&&prior.first_attempt.LOG===1&&prior.first_attempt.ART===0&&prior.first_attempt.decoder===1&&prior.first_attempt.success_verifier===0);
  check("prior.first_attempt_distinct",prior.first_attempt.root_failure_closure==="201e5689544a7bbafa50737900c5c23e16b4887e"&&ledger.previous_first_native_originals_closed===true);
  check("source.whole_approved_source",files["original/"+E.paths.source]===files["prior/APPROVED_SOURCE.lean.txt"]&&fp("original/"+E.paths.source).bytes===67892&&fp("original/"+E.paths.source).sha256===E.target.source_sha256);
  check("source.whole_approved_audit",files["original/"+E.paths.audit]===files["prior/APPROVED_AUDIT.lean.txt"]&&fp("original/"+E.paths.audit).bytes===14176&&fp("original/"+E.paths.audit).sha256===E.target.audit_sha256);
  check("source.full_source_type",files["original/"+E.paths.source].includes(E.endpoint.literal_type)&&E.endpoint.literal_type===prior.endpoint.full_source_type);
  check("source.full_literal_audit_type",files["original/"+E.paths.audit].includes(E.endpoint.audit_literal_type)&&E.endpoint.audit_literal_type===prior.endpoint.full_literal_audit_type);
  check("source.original_boundary",E.endpoint.explicit_arguments===17&&E.endpoint.proof_premises===14&&E.endpoint.conclusion_implications===5&&E.endpoint.additional_public_premises===0&&eq(E.endpoint.new_public_premises,[]));
  check("source.source_candidate",boundary.source_candidate==="f1300886f27fab2d29a6f47121249655cf0d967f"&&boundary.source_sha256===E.target.source_sha256);
  const bootstrap=J("original/"+E.paths.bootstrap_log);
  check("bootstrap.pass",bootstrap.status==="preflight_passed"&&eq(bootstrap.scope,E.scope)&&bootstrap.native_processes_started===0);
  check("run.receipt_schema",run.schema==="p196-r64-fourteen-three-nine-seven-twentieth-native-v1-receipt");
  check("run.failed_only_compile",run.status==="failed"&&run.stages.length===1&&run.targets.length===0);
  check("run.active_head",run.source_commit===actual.head);
  check("run.exact_scope",eq(run.scope,{accepted_inputs:60,new_modules:1,new_endpoints:1,native_stages:3}));
  const stage=run.stages[0],short=E.target.module.split(".").at(-1);
  const stageRoot="/home/runner/work/_temp/r64-fourteen-three-nine-seven-twentieth-native";
  const command=[E.compiler,...E.flags,"-o",stageRoot+"/objects/"+E.target.module.replaceAll(".","/")+".olean",E.target.module.replaceAll(".","/")+".lean"];
  check("run.actual_compile_command",eq(stage.command,command)&&stage.cwd===stageRoot+"/lean");
  check("run.actual_compile_result",stage.stage==="compile"&&stage.module===E.target.module&&stage.status==="failed"&&stage.returncode===1&&stage.seconds===46.044580532);
  check("run.native_one",run.native_processes_started===1&&run.native_launch_attempts===1);
  check("run.old_sources_untouched",run.old_source_compilations===0&&run.old_replays===0&&run.canonical_key_updates===0&&run.canonical_activation===false&&run.version_probes===0);
  check("run.configured_consumer_limits",eq(active.limits,E.limits)&&E.limits.cpu_seconds===1200&&E.limits.wall_seconds===1200&&E.limits.memory_bytes===8589934592&&E.limits.stack_bytes===67108864&&E.limits.cpus===1&&stage.seconds<E.limits.wall_seconds);
  check("run.supplier_limits_separate",prior.supplier_limits.cpu_seconds===300&&prior.supplier_limits.wall_seconds===300);

  check("inputs.sixty_snapshot",run.accepted_import_count===60&&Object.keys(run.accepted_import_snapshot).length===60&&eq(run.accepted_import_snapshot,E.expected_snapshot));
  const links=run.accepted_import_links;
  check("inputs.sixty_exact_links",Object.keys(links).length===60&&Object.entries(E.expected_snapshot).every(([p,sha])=>links[p]?.object_sha256===sha&&links[p]?.target==="/home/runner/work/_temp/r64-fourteen-three-nine-seven-twentieth-native-imports/"+p));
  check("inputs.sole_project_root",run.lean_path===stageRoot+"/objects"&&eq(run.project_lean_roots,[stageRoot+"/objects"]));
  check("graph.exact_current_graph",eq(run.source_graph,E.expected_graph));
  const graphValues=Object.values(run.source_graph).flat();
  check("graph.counts_61_98_5",Object.keys(run.source_graph).length===61&&graphValues.filter(x=>x==="Std").length===5&&graphValues.filter(x=>x!=="Std").length===98);
  check("runtime.exact_contract",eq(run.runtime,E.runtime));
  const inv=run.runtime_inventory_before_native;
  check("runtime.before_inventory",inv.status==="passed"&&inv.manifest_sha256===E.runtime_manifest_identity.sha256&&inv.declared_records===5145&&inv.actual_entries===5151&&inv.declared_regular_files===4672&&inv.expected_records_sha256===E.runtime_records_sha256&&inv.actual_records_sha256===E.runtime_records_sha256);
  check("runtime.before_unchanged",eq(inv.missing,[])&&eq(inv.extra,[])&&eq(inv.changed,[])&&Object.keys(inv.hydrator_parent_directories).length===6&&Object.values(inv.hydrator_parent_directories).every(x=>x.mode===493));
  check("runtime.after_exact_before",eq(run.failure_runtime_postcheck,inv)&&eq(stage.postcheck.runtime,inv)&&eq(run.latest_postcheck.runtime,inv));
  const pc=run.failure_postcheck;
  check("postcheck.imports_unchanged",pc.status==="passed"&&pc.accepted_import_count===60&&pc.actual_link_count===60&&eq(pc.new_object_hashes,{})&&eq(pc.failures,[]));
  check("postcheck.stage_unchanged",stage.postcheck.status==="passed"&&stage.postcheck.accepted_import_count===60&&stage.postcheck.actual_link_count===60&&eq(stage.postcheck.new_object_hashes,{})&&eq(stage.postcheck.failures,[])&&eq(stage.postcheck.mode_failures,[])&&eq(stage.postcheck.restored_objects,{status:"passed",count:60}));
  check("postcheck.latest_exact_stage",eq(run.latest_postcheck,stage.postcheck));
  check("postcheck.modes",run.failure_import_modes.status==="passed");
  check("runtime.unknown_original_fields_preserved",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true);
  const compilePath=E.prefix+"evidence/"+short+".compile.log";
  const diagnostic=files["original/"+compilePath];
  check("diagnostic.log_identity",stage.log===short+".compile.log"&&stage.log_sha256===fp("original/"+compilePath).sha256&&fp("original/"+compilePath).bytes===2411);
  const errors=[...diagnostic.matchAll(/\.lean:(\d+):(\d+): error: omega could not prove the goal:/g)].map(m=>({line:Number(m[1]),column:Number(m[2])}));
  check("diagnostic.exact_five_errors",eq(errors,[1036,1040,1055,1070,1087].map(line=>({line,column:36}))));
  const source=files["original/"+E.paths.source],lines=source.split("\n");
  const start=lines.findIndex(s=>s==="private theorem grand_predecessor_nineteen_frame")+1;
  let end=lines.findIndex((s,i)=>i+1>start&&/^(?:private |public )?(?:theorem|def|lemma|structure) /.test(s));
  if(end<0)end=lines.length;
  check("diagnostic.private_scope",start===997&&end===1126&&errors.every(x=>x.line>start&&x.line<=end));
  const goals=[[1036,"hAl13",13,0],[1040,"hAl14",14,0],[1055,"hAl15",15,0],[1070,"hAl16",16,0],[1087,"hAl17",17,1]];
  for(const [line,name,index,value] of goals)check("diagnostic.source_goal."+line,lines[line-1]===("  have "+name+" : carry A "+index+" = "+value+" := by omega"));
  check("diagnostic.failed_sorryAx_rejected",diagnostic.includes("'"+E.endpoint.endpoint+"' depends on axioms:")&&diagnostic.includes("sorryAx")&&boundary.failed_elaboration_axioms_print_contains_sorryAx===true&&boundary.native_acceptance===false);
  check("diagnostic.root_scope_matches",boundary.private_declaration==="grand_predecessor_nineteen_frame"&&eq(boundary.diagnostic_lines,[1036,1040,1055,1070,1087]));
  check("diagnostic.no_success_stages",boundary.official_replay_started===false&&boundary.imported_audit_started===false&&boundary.new_object===null);
  const complete=[];
  for(const line of files["raw_log/ORIGINAL_JOB_LOG.txt"].split("\n")) {
    const at=line.indexOf("P196_EVIDENCE_JSON ");
    if(at<0)continue;
    try{const obj=JSON.parse(line.slice(at+"P196_EVIDENCE_JSON ".length));if(obj.kind==="complete")complete.push(obj);}catch{}
  }
  check("projection.one_complete_metadata",complete.length===1);
  const m=complete[0]||{files:[]};
  check("projection.transport_failure_boundary",m.scope==="POST_PRESERVATION_BYTE_PROJECTION"&&m.transport_complete===true&&m.all_expected_members_present===false&&m.recorded_job_status==="failure"&&m.native_acceptance_claimed===false&&m.projected_partial_objects_are_not_accepted===true);
  check("projection.export_only_zero_processes",m.native_proof_processes===0&&m.extractor_network_requests===0&&m.hosted_same_artifact_downloads===0&&m.original_provider_acquisition_requests===0);
  check("projection.recorded_decoder_result",receipt.status==="PASS_COMPLETE_COMPACT_ORIGINAL_PROJECTION_DATA"&&receipt.file_count===6&&receipt.files.length===6&&receipt.chunk_count===14&&receipt.echoes===4&&receipt.recorded_job_status==="failure"&&receipt.native_acceptance===false&&receipt.Lean_execution===0&&receipt.provider_requests===0);
  check("projection.metadata_totals",m.raw_bytes===1386572&&m.compressed_bytes===231422&&m.raw_bytes===receipt.raw_bytes&&m.compressed_bytes===receipt.compressed_bytes&&m.files.reduce((s,x)=>s+x.bytes,0)===m.raw_bytes&&m.files.reduce((s,x)=>s+x.compressed_bytes,0)===m.compressed_bytes&&m.files.reduce((s,x)=>s+x.chunks,0)===receipt.chunk_count);
  const expectedNine=[E.paths.bootstrap_log,E.paths.export_manifest,compilePath,E.prefix+"evidence/"+short+".imported_audit.log",E.prefix+"evidence/"+short+".official_replay.log",E.paths.run,E.paths.audit,E.paths.source,E.paths.object].sort();
  check("projection.exact_nine_contract",eq(m.expected_paths.slice().sort(),expectedNine));
  check("projection.same_missing_three",eq(m.missing_files,receipt.missing_files)&&eq(receipt.missing_files.map(x=>x.path).sort(),[E.prefix+"evidence/"+short+".imported_audit.log",E.prefix+"evidence/"+short+".official_replay.log",E.paths.object].sort())&&receipt.missing_files.every(x=>x.reason==="absent_from_preserved_original"));
  for(const f of receipt.files) {
    const got=fp("original/"+f.path),meta=m.files.find(x=>x.path===f.path);
    check("projection.saved_bytes."+f.path,got.bytes===f.bytes&&got.sha256===f.sha256&&got.git_blob_sha1===f.git_blob_sha1);
    check("projection.metadata."+f.path,meta&&["path","bytes","sha256","crc32","original_zip_mode","original_zip_mode_raw","original_permission_mode"].every(k=>meta[k]===f[k])&&meta.encoding==="gzip+base64"&&f.original_zip_mode===420&&f.original_zip_mode_raw===33188&&f.original_permission_mode===420);
    if(f.path!==E.paths.export_manifest)check("export.selected_member."+f.path,eq(manifest.members[f.path],{bytes:f.bytes,sha256:f.sha256}));
  }
  check("projection.reported_archive_only",eq(m.original_inner_archive,receipt.original_inner_archive)&&eq(intake.reported_inner_archive,receipt.original_inner_archive)&&intake.full_archive_verified===false&&receipt.original_inner_archive.bytes===76271475&&receipt.original_inner_archive.sha256==="7794140e15294abe81384c6c88b2125cbd3868854f5ef0cd94c659508f00e12f");
  check("export.failure_schema",manifest.schema==="p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1"&&manifest.job_status==="failure"&&manifest.old_import_roots_exported===false&&manifest.provider_cache_exported===false&&manifest.runtime_binary_archive_exported===false);
  check("export.no_object_replay_audit",receipt.missing_files.every(x=>!(x.path in manifest.members))&&eq(manifest.allowed_new_objects,[E.paths.object]));
  check("export.historical_omissions",manifest.omitted_regular_files.length===11&&eq(manifest.omitted_regular_files.map(x=>x.path).sort(),E.export_omission_expectation.historical_objects.slice().sort())&&manifest.omitted_regular_files.every(x=>x.reason==="not_the_new_object"));
  for(const [p,r] of Object.entries(E.reference_bindings)) {
    const want=p==="gate_pins.json"?fp("active/gate_pins.json"):r;
    check("export.current_reference."+p,eq(manifest.members[E.bootstrap+p],{bytes:want.bytes,sha256:want.sha256}));
  }
  check("export.genuine_controls",eq(manifest.members[E.bootstrap+"INDEPENDENT_CONTROL_REVIEW.json"],{bytes:controlsFp.bytes,sha256:controlsFp.sha256}));
  const artifact=J("original/ARTIFACT_METADATA_ONLY.json");
  check("ledger.counts",intake.log_requests===1&&intake.artifact_requests===0&&intake.decoder_invocations===1&&intake.success_verifier_invocations===0&&ledger.original_log.used===1&&ledger.original_artifact.used===0&&ledger.decoder_invocations===1&&ledger.decoder_completed===1&&ledger.success_verifier_invocations===0);
  check("ledger.closed_original_slot",ledger.original_log.status==="ACQUIRED_ONCE_CLOSED_DURABLE_WHOLE_LOG"&&ledger.original_log.request_attempts===1&&ledger.original_log.successful_acquisitions===1&&ledger.original_artifact.status==="UNREQUESTED");
  check("ledger.actual_metadata",ledger.head===actual.head&&ledger.run_id===actual.run_id&&ledger.job_id===actual.job_id&&ledger.workflow_id===actual.workflow_id&&ledger.attempt===1&&ledger.task===active.native_task&&ledger.fence===1);
  check("ledger.raw_log_provenance",intake.raw_original.bytes===fp("raw_log/ORIGINAL_JOB_LOG.txt").bytes&&intake.raw_original.sha256===fp("raw_log/ORIGINAL_JOB_LOG.txt").sha256&&intake.raw_original.git_blob_sha1===fp("raw_log/ORIGINAL_JOB_LOG.txt").git_blob_sha1&&intake.raw_original.acquisition_owner==="root"&&intake.raw_original.original_acquisitions===1);
  check("ledger.raw_log_two_parent_provenance",intake.raw_original.publication.parent===actual.head&&eq(intake.raw_original.publication.additional_parents,["224766bdce9d4b9fc95826d2c533c50c293c302e"]));
  check("ledger.same_projection",eq(ledger.original_projection,receipt));
  check("ledger.root_only",ledger.original_intake_owner==="Root64"&&ledger.previous_first_native_originals_closed===true);
  check("artifact.metadata_only",artifact.artifacts?.length===1&&artifact.artifacts[0].id===17990033468&&artifact.artifacts[0].workflow_run.id===actual.run_id&&artifact.artifacts[0].workflow_run.head_sha===actual.head&&ledger.original_artifact.used===0);
  check("boundary.no_acceptance",boundary.native_acceptance===false&&boundary.new_object===null&&boundary.P196==="UNDECIDED");
  return {schema:1,status:checks.every(x=>x.pass)?"PASS_SAVED_OWNER_STRING_COMPILE_FAILURE_BOUNDARY":"FAIL_SAVED_OWNER_STRING_COMPILE_FAILURE_BOUNDARY",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,execution:{pure_saved_DATA:true,old_suites_rerun:0,original_provider_requests:0,compact_decoder_invocations:0,success_verifier_invocations:0,controller_invocations:0,Lean_or_native_invocations:0,source_mutations:0},actual};
}
