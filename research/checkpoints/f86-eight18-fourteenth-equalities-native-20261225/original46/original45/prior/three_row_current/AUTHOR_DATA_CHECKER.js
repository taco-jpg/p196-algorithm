
function verifyThreeRowGate(input, hash) {
  const checks = [];
  const check = (id, passed, detail = null) => checks.push({id, passed: passed === true, detail});
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const parse = p => JSON.parse(input.files[p]);
  const fp = s => hash.fingerprint(s);
  const cfg = input.config, files = input.files, pins = input.pins;
  const current = Object.fromEntries(input.rows.map(r=>[r.path,r]));
  const planned = new Set(input.planned_paths);
  check("scope.exact45_1_1_3", eq(cfg.scope,{accepted_inputs:45,new_modules:1,new_endpoints:1,native_stages:3}));
  check("gate.disabled",pins.enabled === false && pins.activation_blockers.length === 3);
  check("scope.unchanged_limits",eq(pins.limits,input.baseline_pins.limits) && eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  check("runtime.exact_whole_original_record",eq(pins.runtime,input.baseline_pins.runtime));
  check("runtime.full5151",pins.runtime.actual_runtime_entry_count === 5151);
  check("toolchain.exact419",pins.toolchain === "leanprover/lean4:v4.19.0");
  check("planned.unique",planned.size === input.planned_paths.length && planned.size === 39);
  check("packet.exact1631",input.expected_total === 1631 && input.reused_rows.length + planned.size === 1631);
  const preservation = parse("BASELINE44_PRESERVATION.json");
  check("preservation.1507",preservation.files.length === 1507 && input.baseline_rows.length === 1507);
  check("preservation.unique",new Set(preservation.files.map(r=>r.original_path)).size === 1507);
  check("preservation.21_overwritten",preservation.files.filter(r=>r.original_path!==r.current_path).length === 21);
  const old = Object.fromEntries(input.baseline_rows.map(r=>[r.path,r]));
  for(const r of preservation.files) {
    const o=old[r.original_path], c=current[r.current_path];
    check("old.exists."+r.original_path,!!o && !!c);
    check("old.mode."+r.original_path,o?.mode==="100644" && c?.mode==="100644" && r.mode==="100644");
    check("old.git."+r.original_path,o?.git_blob_sha1===r.git_blob_sha1 && c?.git_blob_sha1===r.git_blob_sha1);
    check("old.size."+r.original_path,o?.bytes===r.bytes && c?.bytes===r.bytes);
    check("old.sha."+r.original_path,o?.sha256===r.sha256 && c?.sha256===r.sha256);
    check("old.path."+r.original_path,r.current_path === (planned.has(r.original_path)?"prior/accepted44/"+r.original_path:r.original_path));
  }
  const rev=parse("three_row_review/INDEPENDENT_SOURCE_REVIEW.json");
  const binding=parse("three_row_review/INDEPENDENT_BINDINGS.json");
  const publicType=parse("three_row_source/PUBLIC_TYPES.json");
  const source=files[cfg.new_source],audit=files[cfg.new_audit];
  const marker="theorem "+cfg.new_endpoint.split(".").at(-1);
  const literal=source.split(marker)[1].split(" := by")[0];
  const auditLiteral=audit.split("\nexample")[1].split(" :=")[0];
  check("source.exactSHA",fp(source).sha256==="a53a0b1b098855361392b6a5f3761a2023556a5b0f908235ca4b455afbc00863");
  check("audit.exactSHA",fp(audit).sha256==="585bba7f81eb00f461b0ba51e359de5d69378b8e55dd335450f9fe67c3979ebb");
  check("source.bytes31146",fp(source).bytes===31146);
  check("audit.bytes3359",fp(audit).bytes===3359);
  check("review.exact_body",fp(files["three_row_review/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="0e6de592ac24c18bd3ea6f606b54d515cf2c2fafc79fff8a57f12f85f610d0e1");
  check("review.real_candidate",rev.candidate.commit===cfg.source_commit && rev.candidate_commit===cfg.source_commit);
  check("review.real_scope",eq(rev.scope,{accepted_inputs:45,pending_inputs:0,new_modules:1,endpoints:1,prospective_native_stages:3}));
  check("review.uncompiled",rev.status==="PASS_UNCOMPILED" && rev.native_acceptance===null);
  check("review.full17_14_five",rev.original_binders===17 && rev.original_premises===14 && rev.original_conclusion_implications===5);
  check("source.full_type",literal===rev.complete_source_type && literal===publicType.complete_source_type);
  check("audit.full_type",auditLiteral===rev.complete_literal_audit_type && auditLiteral===publicType.complete_literal_audit_type);
  check("type.leading_LF",literal.startsWith("\n")&&!literal.startsWith("\n\n")&&auditLiteral.startsWith("\n")&&!auditLiteral.startsWith("\n\n"));
  check("type.full_telescope",literal.split(" :\n")[0]===rev.public_telescope && auditLiteral.split(" :\n")[0]===rev.public_telescope);
  check("type.17_telescope_binders",(rev.public_telescope.match(/\([A-Za-z][^\n:]*:/g)||[]).length===17);
  check("audit.33_retained",(auditLiteral.match(/\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g)||[]).length===33);
  const fiveRows=[...auditLiteral.matchAll(/\((\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  check("audit.three_exact_rows",eq(fiveRows,[[14,18,0,1,0],[15,9,1,0,1],[16,18,1,1,0]]));
  check("source.no_edit_alias",source===files["three_row_source/"+rev.source.file] && audit===files["three_row_source/"+rev.audit.file]);
  check("review.74_current_bodies",binding.files.length===74 && binding.files.reduce((s,r)=>s+r.bytes,0)===2523670);
  check("review.1807_checks",rev.static_verification.check_count===1807 && binding.current_check_report.check_count===1807 && binding.current_check_report.failed.length===0);
  for(const r of binding.files) {
    const path="three_row_source/"+r.path, got=fp(files[path]), row=current[path];
    check("source_packet.fullbody."+r.path,got.bytes===r.bytes && got.sha256===r.sha256 && got.git_blob_sha1===r.git_blob_sha1);
    check("source_packet.current_git."+r.path,!!row && row.mode===r.mode && row.git_blob_sha1===got.git_blob_sha1);
  }
  const originalManifest=parse("prior/accepted44/accepted_imports.json"), manifest=parse("accepted_imports.json");
  check("manifest.resolver_schema",manifest.schema==="p196-r71-global-accepted-provider-manifest-v1" && manifest.enabled===true);
  check("manifest.original44",originalManifest.imports.length===44 && eq(manifest.imports.slice(0,44),originalManifest.imports));
  check("manifest.45",manifest.imports.length===45 && new Set(manifest.imports.map(r=>r.module)).size===45);
  check("manifest.providers_unchanged",eq(manifest.providers,originalManifest.providers));
  const component=parse("TENTH_ACCEPTED_COMPONENT.json"), acceptance=parse("three_row_source/authority/TENTH_ROOT_ACCEPTANCE.json");
  check("manifest.exact_admitted_row",eq(manifest.imports[44],component.row) && eq(component.row,parse("three_row_source/INPUT_SPEC45.json").supplemental_accepted_tenth));
  check("admission.current90254",component.row.original_acceptance.root_acceptance.commit===cfg.root_acceptance_commit && cfg.root_acceptance_commit==="90254ffa0ea44648ca77b440c752143ca6adaf62");
  check("admission.root_full_body",fp(files["three_row_source/authority/TENTH_ROOT_ACCEPTANCE.json"]).sha256==="17ac3659b81739055280690901b08ead6ce3e6c217536dab45492cc6e3303399" && eq(component.root_acceptance,acceptance));
  check("admission.original_status",acceptance.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT" && acceptance.original_run.run_id===51925860684 && acceptance.original_run.attempt===1);
  check("admission.null_key_trace",component.row.trace===null && component.row.canonical_replay_key===null);
  check("admission.qualifications",eq(component.row.original_acceptance.qualifications,acceptance.qualifications));
  for(const role of ["source","object"]) {
    const x=component.row[role], a=acceptance[role];
    check("admission.provider."+role,x.kind==="repository_file" && x.commit==="3e62a79bcfba8634d7dfc21a6a52de6b3aa7ba90" && x.bytes===a.bytes && x.sha256===a.sha256 && x.git_blob===a.git_blob_sha1 && x.original_mode===420);
  }
  const object=current["accepted_tenth/OuterElevenTenEightEighteenTenthSupport.olean"];
  check("admission.raw_git_reuse",object?.git_blob_sha1==="898ec78c7ea88aa3a354d0004eb296a8a08e380d" && object?.bytes===2828440 && object?.sha256==="ccc8fe55290b887ff464d02516c394dc522d755379d8bc5c6d1c409cc0b6638e");
  check("manifest.original44_whole_copy",files["prior/accepted44/accepted_imports.json"]===files["three_row_source/authority/ORIGINAL_ACCEPTED_INPUTS44.json"]);
  const closure=parse("EXACT_SOURCE_CLOSURE.json"), graph=closure.graph;
  check("graph.45_1_46",closure.accepted_inputs===45 && closure.pending_inputs===0 && closure.new_modules===1 && closure.total_nodes===46 && Object.keys(graph).length===46);
  check("graph.reviewed_whole",eq(graph,parse("three_row_source/EXACT_SOURCE_CLOSURE.json").graph));
  check("graph.82project",Object.values(graph).flat().filter(n=>n.startsWith("P196.")).length===82);
  check("graph.5Std",Object.values(graph).flat().filter(n=>n==="Std").length===5);
  check("graph.only_Tenth_import",eq(graph[cfg.new_module],[cfg.new_accepted_module]));
  const reached=new Set(), active=new Set();let graphOK=true;
  function visit(n){if(n==="Std")return;if(!graph[n]||active.has(n)){graphOK=false;return;}if(reached.has(n))return;active.add(n);for(const d of graph[n])visit(d);active.delete(n);reached.add(n);}
  visit(cfg.new_module);check("graph.exact_reachable_acyclic",graphOK && reached.size===46);
  const controller=files["run_gate.py"], workflow=files["WORKFLOW.yml"];
  const cd=parse("CURRENT_CONTROLLER_DELTA.json"), wd=parse("CURRENT_WORKFLOW_DELTA.json");
  const cg=Array.isArray(cd.groups)?cd.groups:cd.replacements||cd.changes||input.controller_deltas;
  const wg=Array.isArray(wd.groups)?wd.groups:wd.replacements||wd.changes||input.workflow_deltas;
  function undo(body,groups,label) {
    let s=body;
    for(let i=groups.length-1;i>=0;i--) {
      const g=groups[i],count=g.count||1,n=s.split(g.after).length-1;
      check(label+".after_count."+i,n===count);
      if(n!==count)continue;
      s=s.split(g.after).join(g.before);
    }
    return s;
  }
  check("controller.19_groups",cg.length===19);
  check("workflow.8_groups",wg.length===8);
  check("controller.whole_inverse",undo(controller,cg,"controller")===input.baseline_controller);
  check("workflow.whole_inverse",undo(workflow,wg,"workflow")===input.baseline_workflow);
  const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
  check("native.whole_span_exact",native(controller)===native(input.baseline_controller));
  check("native.3921",fp(native(controller)).bytes===3921 && fp(native(controller)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  check("native.only_three_commands",controller.includes('for stage_name in ("compile", "official_replay", "imported_audit")') && controller.includes('record["native_processes_started"] == 3'));
  check("native.no_old_main_call",!controller.includes("original.main(") && !controller.includes("validate_original44_authority.main"));
  check("native.stop_on_failure",controller.includes('if row["returncode"] != 0:\n                raise RuntimeError("Actual stage failure: " + label)'));
  check("guard.inputs_failure_fatal",controller.includes('if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"'));
  check("guard.runtime_failure_fatal",controller.includes('if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"'));
  check("guard.mode_failure_fatal",controller.includes('if result["mode_failures"]:\n            result["status"] = "failed"'));
  check("gate.disabled_returns2",controller.includes('if pins.get("enabled") is not True:\n        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)\n        return 2'));
  const claim=parse("ACTUAL_NATIVE_CLAIM.json").task;
  check("claim.genuine_exact_snapshot",eq(claim,input.claim) && claim.fence===1 && claim.taskId==="p196-r64-eight18-threerow-native-45-1-1" && claim.agentNumber===64 && claim.owner==="bowen" && claim.status==="active" && claim.resultEventId===null && claim.expiresAt-claim.updatedAt===900000);
  check("claim.strict_matching_guards",controller.includes('claim["fence"] == pins.get("native_task_fence")') && controller.includes('claim.get("agentNumber") == 64') && controller.includes('claim.get("owner") == "bowen"'));
  check("workflow.route",workflow.includes("branches: ["+cfg.branch+"]") && workflow.includes("'refs/heads/"+cfg.branch+"'") && workflow.includes("Path('"+cfg.workflow+"')"));
  check("workflow.outer90",workflow.includes("timeout-minutes: 90"));
  check("workflow.first_only",workflow.includes("github.run_attempt == 1"));
  check("workflow.metadata_before_cache",workflow.indexOf(' --check')<workflow.indexOf('mkdir "$RUNNER_TEMP/r64-eight18-threerow-native-cache"'));
  check("workflow.cache_before_runtime",workflow.indexOf("TENTH_MODULE =")<workflow.indexOf("- name: Restore the exact previously exported runtime"));
  check("workflow.cache_exact_group",workflow.includes(input.preseed));
  check("workflow.cache_accepted_source_bytes",input.preseed.includes('"/imports/%d/%s" % (index, role)') && input.preseed.includes("os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW") && input.preseed.includes("0o444") && input.preseed.includes("os.fsync(output.fileno())"));
  check("workflow.cache_prior_preservation",input.preseed.includes("previous[old_spec") && input.preseed.includes("before_names | {r[\"sha256\"] for r in TENTH_EXPECTED.values()}"));
  check("workflow.no_cache_provider_request",!/(urlopen|requests\.|subprocess|gh api)/.test(input.preseed));
  check("workflow.projection_after_seal",workflow.indexOf("with zipfile.ZipFile(out,'w'")<workflow.indexOf("text_targets={"));
  check("workflow.source_projection",workflow.includes('{"bytes":31146,"sha256":"a53a0b1b098855361392b6a5f3761a2023556a5b0f908235ca4b455afbc00863"}'));
  check("workflow.audit_projection",workflow.includes('{"bytes":3359,"sha256":"585bba7f81eb00f461b0ba51e359de5d69378b8e55dd335450f9fe67c3979ebb"}'));
  check("workflow.old_object_omission",workflow.includes("if path.suffix=='.olean' and name not in allowed_objects:") && workflow.includes("'old_import_roots_exported':False"));
  const req=parse("CONTROL_REVIEW_REQUIREMENTS.json"), pending=parse("INDEPENDENT_CONTROL_REVIEW.json");
  check("control.no_invented_approval",pending.status==="PENDING_INDEPENDENT_CONTROL_REVIEW" && pending.approved_scope===null && pending.approved_immutable_input_sha256===null);
  check("control.required_real_status",req.required_status===cfg.required_status && controller.includes("'"+cfg.required_status+"'"));
  check("control.exact_counts",req.current_packet_files===1631 && req.required_pin_count===1630 && req.required_immutable_approvals===1629 && req.required_code_hash_count===9);
  check("control.only_file_sha_descriptor",eq(Object.keys(pins.control_review),["file","sha256"]));
  check("control.exact_scope_limits",eq(req.approved_scope,pins.new_scope) && eq(req.approved_limits,pins.limits));
  check("control.nine_code_rows",Object.keys(req.approved_code_sha256).length===9);
  for(const [path,sha] of Object.entries(req.approved_code_sha256))check("control.code."+path,current[path]?.sha256===sha);
  check("control.actual_source_review_schema",controller.includes('source_review["static_verification"]["check_count"] == 1807') && controller.includes('len(binding["files"]) == 74') && controller.includes('source_review["candidate"]["packet_tree"] == "ff91095ed487853b36b4aa4404ad8f3effc12e9e"'));
  const config=parse("CURRENT_CONFIG_DELTA.json"), undone=JSON.parse(JSON.stringify(pins));
  for(const g of config.changes){if(g.before_exists)undone[g.field]=g.before;else delete undone[g.field];}
  undone.files=input.baseline_pins.files;
  check("config.16_groups",config.changes.length===16);
  check("config.whole_inverse",JSON.stringify(undone,null,2)+"\n"===input.baseline_pins_text);
  const md=parse("CURRENT_MANIFEST_DELTA.json"), restored=JSON.parse(JSON.stringify(manifest));
  for(const g of md.changes){if(g.before_exists)restored[g.field]=g.before;else delete restored[g.field];}
  check("manifest.five_groups",md.changes.length===5);
  check("manifest.whole_inverse",JSON.stringify(restored,null,2)+"\n"===files["prior/accepted44/accepted_imports.json"]);
  for(const [path,body] of Object.entries(files)) {
    if(!current[path])continue;
    const r=current[path],v=fp(body);
    check("known_body."+path,v.sha256===r.sha256 && v.bytes===r.bytes && v.git_blob_sha1===r.git_blob_sha1 && r.mode==="100644");
  }
  const failed=checks.filter(c=>!c.passed);
  return {schema:1,status:failed.length?"AUTHOR_DATA_BLOCKER":"PASS_DATA_ONLY_INACTIVE_GATE_AUTHOR_CHECKS",check_count:checks.length,all_checks_pass:failed.length===0,failed,checks,limits:{controller_executions:0,helpers_executed:0,Python_AST:0,Lean:0,models:0,provider_or_original_acquisitions:0,ref_mutations:0},qualification:"Pure JSON, text, immutable identity and reversible-delta checks. This does not execute any controller/helper, perform native proof checking, or grant independent approval."};
}
