function validateOriginal33(input, sha256, utf8) {
  const checks=[];
  function check(name, ok, detail=null) { checks.push({name,pass:!!ok,detail}); }
  function same(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
  function sameSet(a,b) { return same([...a].sort(),[...b].sort()); }
  const gate=input.gate.data, core=input.core.data, intake=input.intake.data;
  const targets=input.manifest.targets, prior=input.previous_core.pairs;
  const known=new Map(prior.map(x=>[x.module,x]));
  const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
  const prefix="/p196_exact470_completion33/";
  const member=p=>{if(!p.includes(prefix))return null;return p.split(prefix)[1];};
  check("published_original_log_exact_bytes",utf8(input.original_log).length===301639&&sha256(input.original_log)==="66b03407d6e75f9c6e231f8747df26fa23eb101376bf72eab5ca349802244c32");
  check("original_run_identity",input.original_run.id===51783003146&&input.original_run.head_sha==="0325dc076d45ad3a13f0bc15eb7cfa9d6c181e24"&&input.original_run.run_attempt===1&&input.original_run.event==="push"&&input.original_run.status==="completed"&&input.original_run.conclusion==="failure");
  check("terminal_immutable_commit",input.terminal_commit.sha==="715088652fbfd10095e61bbb86c82995983508bb"&&input.terminal_commit.tree.sha==="226a436a9cda4a3a648d38d0358b1d342d6ce025");
  check("terminal40_files",input.terminal_tree.tree.filter(x=>x.type==="blob").length===40&&!input.terminal_tree.truncated);
  check("static_intake_proof_preservation_step_partition", [3,4,5,6,7,8,10,11].every(n=>input.original_steps.find(x=>x.number===n)?.conclusion==="success")&&input.original_steps.find(x=>x.number===9)?.conclusion==="failure");
  check("published24_receipts",Object.keys(input.frames).length===24&&Object.keys(input.terminal_readbacks).length===24);
  for(const [path,frame] of Object.entries(input.frames)) {
    check("receipt_hash:"+path,sha256(frame.raw)===frame.sha256&&utf8(frame.raw).length===frame.bytes);
    const published=input.terminal_readbacks["receipts/"+path];
    check("receipt_exact_published_bytes:"+path,published?.raw===frame.raw&&published?.sha256===frame.sha256);
  }
  check("gate_receipt_framed_body",input.frames["new_target_gate/receipt.json"].raw===input.gate.raw);
  check("intake_receipt_framed_body",input.frames["intake.json"].raw===input.intake.raw);
  check("source33_order",same(gate.targets.map(x=>x.module),targets.map(x=>x.module))&&same(gate.requested_new_modules,targets.map(x=>x.module)));
  check("scope33_68",targets.length===33&&input.registry.modules.length===33&&input.endpoint_statements.length===68&&gate.requested_endpoint_audits===68);
  check("source321_actual_tree",input.source_tree.tree.filter(x=>x.type==="blob").length===321&&!input.source_tree.truncated&&input.source_binding.data.source_packet_file_count===321);
  const stree=new Map(input.source_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  for(const row of input.source_binding.data.actual_tree_file_readbacks) check("source_tree:"+row.relative_path,stree.get(row.relative_path)?.sha===row.git_blob_sha&&stree.get(row.relative_path)?.size===row.bytes);
  check("approved470_prefix",prior.length===470&&sha256(input.previous_core_raw)==="884bdabb59ba1bb1dac9a6e22b8645d32106e699766e1231eb0f192ebf29f168"&&core.previous_core_sha256===sha256(input.previous_core_raw)&&same(core.pairs.slice(0,470),prior));
  check("core486_exact_original_pin",core.pairs.length===486&&sha256(input.core.raw)==="90a55598bd67c0b58f3ca999c80fe07c57d49fd65eb1e6721f4c9128e0d78aee"&&new Set(core.pairs.map(x=>x.module)).size===486);
  check("gate_original_partition",gate.new_objects_checked===16&&gate.endpoint_audits_checked===38&&gate.failed_modules.length===3&&gate.blocked_modules.length===14&&gate.accepted_object_pairs_unchanged===470);
  check("zero_accepted_reexecution",gate.accepted_dependency_compilations_in_this_gate===0&&gate.accepted_dependency_replays===0&&intake.accepted_source_compilations===0&&intake.accepted_object_replays===0&&intake.new_source_compilations===0&&intake.new_object_replays===0&&intake.endpoint_audits_executed===0);
  check("actual470_intake_pins",intake.reused_pair_count===470&&intake.observed_core_sha256===sha256(input.previous_core_raw)&&intake.controller_sha256==="77e5df81871f46580db0ea3e2587b24bb9ba8712fe5fc775d558ef64371533a0"&&intake.cohort_binding_sha256==="0dc8ec637581dad763f46a89b53c9b757e1af2d04d0f01ebe50fe8890009179e"&&intake.accepted_manifest_sha256==="6828adda6b9df20c90d7d259574defb09cbc1a53f59ae01517654604646febce");
  const staticReceipt=input.frames["static_review_validation.json"].data;
  check("blocking_original_static_pass",staticReceipt.status==="PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"&&staticReceipt.source_files===321&&staticReceipt.intake_files===845&&staticReceipt.input_files===1175&&staticReceipt.new_modules===33&&staticReceipt.endpoints===68&&staticReceipt.controller_python_ast_parsed===true&&staticReceipt.gate_function_identical_to_reviewed_completion13===true&&staticReceipt.read_plan_identical===true);
  check("static_controller_and_workflow_hashes",staticReceipt.controller_sha256===input.controls["completion33_runner.py"].sha256&&staticReceipt.workflow_sha256===input.controls["workflow.yml.txt"].sha256&&staticReceipt.control_manifest_sha256===input.controls["control_manifest.json"].sha256&&staticReceipt.validator_sha256===input.controls["validate_static.py"].sha256);
  for(const [name,row] of Object.entries(input.controls)) check("current_control_bytes:"+name,sha256(row.raw)===row.sha256&&utf8(row.raw).length===row.bytes);
  const derived=[],passed=[],failed=[],blocked=[];let eps=0;
  for(let i=0;i<targets.length;i++) {
    const t=targets[i],g=gate.targets[i],s=input.sources[t.module];
    check("new_target_not_previously_accepted:"+t.module,!prior.some(p=>p.module===t.module));
    check("target_frozen_source:"+t.module,g.source_sha256===t.source_sha256&&sha256(s.raw)===t.source_sha256&&utf8(s.raw).length===t.source_utf8_bytes);
    const imports=s.raw.split("\n").filter(x=>/^\s*import\s+/.test(x)).flatMap(x=>x.replace(/--.*$/,"").trim().replace(/^import\s+/,"").split(/\s+/));
    check("target_actual_imports:"+t.module,same(imports,t.imports));
    check("target_registered_endpoints:"+t.module,same(g.endpoints,t.endpoints)&&t.endpoints.every(e=>input.registry.endpoint_modules[e]===t.module));
    if(g.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS") {
      blocked.push(t.module);
      const missing=t.imports.filter(m=>m.startsWith("P196.")&&!known.has(m));
      check("blocked_actual_unavailable_imports:"+t.module,missing.length>0&&sameSet(g.missing_imports,missing)&&!g.builder_receipt&&!known.has(t.module));
      continue;
    }
    const frame=input.frames[member(g.builder_receipt)], b=frame?.data;
    check("builder_exact_receipt:"+t.module,!!frame&&frame.sha256===g.builder_receipt_sha256&&b.module===t.module&&b.source_sha256===t.source_sha256);
    if(!b)continue;
    check("builder_exact_source_path:"+t.module,member(b.source)==="lean/"+t.target_source_path&&member(b.source_snapshot)===member(g.builder_receipt).replace(/receipt.json$/,"source.lean"));
    check("builder_pinned_tools:"+t.module,b.lean_sha256===intake.lean_sha256&&b.checker_sha256===intake.checker_sha256);
    const comp=b.steps.find(x=>x.name==="compile"),replay=b.steps.find(x=>x.name==="official_kernel_replay");
    check("builder_compile_single_thread_exact_target:"+t.module,!!comp&&comp.command.includes("-j1")&&comp.command[comp.command.length-1]===b.source&&comp.command.includes(b.source.replace(/\.lean$/,".olean")));
    if(g.status==="FAILED_NOT_ACCEPTED") {
      failed.push(t.module);const log=input.failed_logs[t.module.split(".").pop()];
      check("failure_retained_not_accepted:"+t.module,b.passed!==true&&comp.exit_code!==0&&!known.has(t.module));
      check("failure_full_original_log_digest:"+t.module,log&&sha256(log.raw)===comp.log_sha256&&log.sha256===comp.log_sha256);
      continue;
    }
    check("accepted_status:"+t.module,g.status==="PASSED");if(g.status!=="PASSED")continue;
    passed.push(t.module);eps+=t.endpoints.length;
    check("compile_and_same_object_official_replay:"+t.module,b.passed===true&&b.source_unchanged===true&&comp.exit_code===0&&replay?.exit_code===0&&replay.command[replay.command.length-1]===t.module&&b.olean_sha256===g.object_sha256&&/^[0-9a-f]{64}$/.test(g.object_sha256));
    check("builder_registered_axiom_audit:"+t.module,b.axiom_audit_passed===true&&sameSet(Object.keys(b.axioms),t.endpoints)&&Object.values(b.axioms).every(xs=>xs.every(a=>allowed.has(a))));
    check("imported_registered_axiom_audit:"+t.module,g.imported_endpoint_audit?.exit_code===0&&g.imported_endpoint_audit.error_class===null&&g.imported_endpoint_audit.command.includes("-j1")&&sameSet(Object.keys(g.imported_endpoint_axioms),t.endpoints)&&Object.values(g.imported_endpoint_axioms).every(xs=>xs.every(a=>allowed.has(a))));
    check("accepted_imports_available_in_original_order:"+t.module,t.imports.every(m=>!m.startsWith("P196.")||known.has(m)));
    const tuple={module:t.module,source_sha256:t.source_sha256,object_sha256:g.object_sha256,imports:t.imports};
    derived.push(tuple);known.set(t.module,tuple);
    for(const e of t.endpoints) {
      const frozen=input.endpoint_statements.find(x=>x.module===t.module&&x.name===e);
      const accepted=input.root_accepted_statements.find(x=>x.module===t.module&&x.name===e);
      check("accepted_exact_endpoint_header:"+e,!!frozen&&!!accepted&&frozen.source_sha256===s.sha256&&sha256(frozen.header)===frozen.header_sha256&&s.raw.includes(frozen.header)&&accepted.header===frozen.header&&accepted.header_sha256===frozen.header_sha256&&accepted.source_sha256===s.sha256);
      check("accepted_endpoint_exact_axioms:"+e,accepted?.actual_axiom_audit_executed===true&&same(accepted.imported_axioms,g.imported_endpoint_axioms[e])&&accepted.original_gate_receipt_sha256===input.gate.sha256);
    }
  }
  check("partition16_3_14_and38",passed.length===16&&failed.length===3&&blocked.length===14&&eps===38&&same(failed,gate.failed_modules)&&same(blocked,gate.blocked_modules));
  check("new16_ordered_core_suffix",same(derived.map(x=>x.module),core.pairs.slice(470).map(x=>x.module))&&derived.every((x,i)=>["module","source_sha256","object_sha256","imports"].every(k=>same(x[k],core.pairs[470+i][k]))));
  check("new16_root_list_exact",input.root_new_pairs.length===16&&derived.every((x,i)=>["module","source_sha256","object_sha256","imports"].every(k=>same(x[k],input.root_new_pairs[i][k]))));
  check("accepted38_statement_set",input.root_accepted_statements.length===38&&new Set(input.root_accepted_statements.map(x=>x.name)).size===38);
  check("root350_check_report_bound",input.root_review.data.checks===350&&input.root_validation.data.checks_count===350&&sha256(input.root_validation.raw)===input.root_review.data.validation_sha256&&input.root_validation.data.checks.every(x=>x.pass===true));
  check("no_general_problem_claim",core.whole_original_gate_passed===false&&gate.p196_decided===false&&input.root_review.data.p196_decided===false&&input.root_review.data.First228_witness===false&&input.root_review.data.complete_returning_cap===false);
  check("custody_original_identifiers",input.custody.artifact_id===17847905705&&input.custody.artifact_bytes===462905302&&input.custody.github_artifact_digest==="sha256:45f7518aaa4283cb0564c8ec9b446127b7244ef34a5687c98bfe37fa0adc3d21"&&input.custody.github_original_archive_tool_downloads===1&&input.custody.backing_file_id==="file_00000000c63891f582815035ead5d28c");
  const failures=checks.filter(x=>!x.pass);
  return {schema:"p196-original33-independent-receipt-source-acceptance-checks/v1",status:failures.length?"REJECT":"PASS_INDEPENDENT_PUBLISHED_ORIGINAL_RECEIPT_AND_SOURCE_BINDINGS",checks_count:checks.length,checks,failures,accepted_previous:470,accepted_new:16,accepted_total:486,endpoint_audits:38,failed:3,blocked:14,derived_new_pairs:derived,proof_calls:0,archive_member_reads:0,object_reads:0,workflow_job_log_tool_reads:0,scope_limit:"Source bytes freshly read from immutable Git and original receipts independently parsed from Root's already-published log. Object identities and source-snapshot status are bound by original builder/replay receipts; no local archive/object CRC or fresh object hashing is claimed. Exact archive metadata validation remains pending."};
}
