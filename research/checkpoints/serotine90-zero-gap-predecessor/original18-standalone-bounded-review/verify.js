function verifyOriginal18StandaloneBounded(input) {
  const checks=[],check=(name,ok)=>checks.push({name,passed:!!ok}),eq=(name,a,b)=>check(name,JSON.stringify(a)===JSON.stringify(b));
  const U=new Function(input.byte_utility.raw+";return P196RawDataBytes;")(),id=s=>U.rawIdentity(U.utf8Encode(s));
  function identity(name,row){const a=id(row.raw),p=row.pin;check(name+".git",a.computed_git_blob===(p.git_blob||p.computed_git_blob));check(name+".bytes",a.bytes===p.bytes);check(name+".sha",a.sha256===p.sha256);}
  for(const name of["baseline","selected","scope","template","runtime_descriptor","runtime_schema_supplier"])identity(name,input[name]);
  for(const[name,row]of Object.entries(input.exact_current291))identity("actual291."+name,row);
  const raw=input.selected.raw,old=input.baseline.raw,s=JSON.parse(input.scope.raw),b=JSON.parse(input.template.raw),rt=JSON.parse(input.runtime_descriptor.raw);
  const a=JSON.parse(input.exact_current291.acceptance.raw),c=JSON.parse(input.exact_current291.canonical.raw),f=JSON.parse(input.exact_current291.imported.raw),intake=JSON.parse(input.exact_current291.intake.raw),p=s.current291;
  check("input_schema",input.schema==="p196-original18-standalone-bounded-source-review-input-v1");
  check("selected_b214",id(raw).computed_git_blob==="b2144948e8a16ce4a37393a21ea4fc3558b8e50b");
  check("scope_fixed_pin",raw.includes('SCOPE_GIT = "e167ee7ee31a54fedd25ba7c03b58eb6ca40ed3f"')&&raw.includes('SCOPE_SHA256 = "'+id(input.scope.raw).sha256+'"'));
  check("scope25_15_4_6",s.source_nodes.length===25&&s.accepted_dependencies.length===15&&s.infrastructure.length===4&&s.targets.length===6);
  check("new8_110",s.targets.reduce((n,r)=>n+r.full_statements.length,0)===8&&s.targets.reduce((n,r)=>n+r.full_statements.reduce((m,x)=>m+x.explicit_arguments,0),0)===110);
  check("infra39_199",s.infrastructure.reduce((n,r)=>n+r.full_statements.length,0)===39&&s.infrastructure.reduce((n,r)=>n+r.full_statements.reduce((m,x)=>m+x.arguments.length,0),0)===199);
  check("no_new_foundation_build",s.accepted_dependencies.some(x=>x.module===p.foundation)&&!s.infrastructure.some(x=>x.module===p.foundation)&&!s.targets.some(x=>x.module===p.foundation));
  check("same_source_base",a.source_commit===p.source_commit&&a.base_commit===p.base_commit);
  check("actual_status",a.status==="TWENTYTWO_FIRST_AND_TWENTYFOUR_FULL_STATEMENTS_ACCEPTED"&&c.status==="passed"&&f.status==="ALL_TWENTYFOUR_FULL_IMPORTED_EXAMPLES_PASSED");
  for(const n of["rules","build","kernel_replay","axioms"])check("actual_phase."+n,c.phases[n].status==="passed");
  check("actual_22_24_382",a.first_same_object_replays===22&&a.full_imported_examples===24&&a.explicit_arguments===382&&a.synthetic_ledger_entries===0);
  const keys={...a.retained_accepted_keys,...a.accepted_module_keys};
  check("actual_disjoint_keys",Object.keys(a.retained_accepted_keys).every(k=>!(k in a.accepted_module_keys)));
  check("actual37",Object.keys(keys).length===37);eq("actual_key_map",Object.entries(keys).sort(([a],[b])=>a.localeCompare(b)),Object.entries(p.all_37_accepted_keys).sort(([a],[b])=>a.localeCompare(b)));
  check("foundation_absence_claim",a.foundation_key_present_in_current_ledger===false&&p.foundation_key_must_remain_absent===true);
  check("genuine_ledger15176",p.ledger.bytes===15176&&a.current_ledger.bytes===15176&&p.ledger.sha256===a.current_ledger.sha256&&p.ledger.git_blob===a.current_ledger.computed_git_blob);
  eq("imported_ledger_epoch",f.ledger_before,f.ledger_after);
  eq("imported259_before_after",f.all259_product_fingerprints_before,f.all259_product_fingerprints_after);
  eq("acceptance259_epoch",f.all259_product_fingerprints_before,a.all259_product_fingerprints);
  check("259_members",Object.keys(a.all259_product_fingerprints).length===259);
  check("compiler_version_compatibility",c.compiler_version===s.runtime.expected_version&&c.toolchain==="leanprover/lean4:v4.19.0");
  const reader=raw.slice(raw.indexOf("def validate_current291("),raw.indexOf("\ndef runtime_inventory("));
  const aliases={p,a,c,f,intake};
  for(const alias of Object.keys(aliases)){
    const rx=new RegExp("\\b"+alias+"\\[\\\"([^\\\"]+)\\\"\\]","g");
    for(const key of new Set([...reader.matchAll(rx)].map(x=>x[1])))check("actual_direct_key."+alias+"."+key,Object.hasOwn(aliases[alias],key));
  }
  for(const row of s.accepted_dependencies){
    const node=s.source_nodes.find(x=>x.module===row.module),src=intake.protected_sources.files[node.canonical_path],obj=a.all259_product_fingerprints[row.original_member];
    check("selected_key."+row.module,row.accepted_key===keys[row.module]);
    check("selected_source."+row.module,src.computed_git_blob===node.git_blob&&src.sha256===node.sha256);
    check("selected_object."+row.module,obj.bytes===row.object.bytes&&obj.sha256===row.object.sha256);
    check("selected_context."+row.module,row.context_object===row.module.replaceAll(".","/")+".olean");
  }
  const maps={"scope":s,"self.scope":s,"self.limits":s.limits,"rt":s.runtime};
  for(const[alias,obj]of Object.entries(maps)){
    const rx=new RegExp("\\b"+alias.replaceAll(".","\\.")+"\\[\\\"([^\\\"]+)\\\"\\]","g");
    for(const key of new Set([...raw.matchAll(rx)].map(x=>x[1])))check("source_contract_key."+alias+"."+key,Object.hasOwn(obj,key));
  }
  const safe=x=>typeof x==="string"&&x.length>0&&!x.startsWith("/")&&!x.includes("\\")&&x.split("/").every(y=>y!==""&&y!=="."&&y!=="..");
  const context=[];
  for(const row of s.source_nodes){context.push(row.context_path);check("source_path."+row.module,safe(row.input_path)&&row.context_path===row.module.replaceAll(".","/")+".lean");}
  for(const row of [...s.infrastructure,...s.targets]){
    context.push(row.context_audit,row.context_object);
    for(const k of["module","context_source","context_object","audit_input","context_audit","audit","full_statements","source_axiom_endpoints"])check("stage_field."+row.module+"."+k,Object.hasOwn(row,k));
    check("stage_paths."+row.module,[row.context_source,row.context_object,row.audit_input,row.context_audit].every(safe));
    check("stage_object_path."+row.module,row.context_object===row.module.replaceAll(".","/")+".olean");
  }
  for(const row of s.accepted_dependencies)context.push(row.context_object);
  check("context60_unique",context.length===60&&new Set(context).size===60&&context.every(safe));
  const available=new Set(s.accepted_dependencies.map(x=>x.module));
  for(const row of [...s.infrastructure,...s.targets]){
    const imports=row.imports||row.source.imports;
    for(const dep of imports.filter(x=>x!=="Std"))check("stage_dependency."+row.module+"->"+dep,available.has(dep));
    available.add(row.module);
  }
  check("final25",available.size===25);
  check("explicit_P196Research82",s.module_identity.outside_lake_glob.length===2&&s.module_identity.lakefile_changed===false&&s.targets.slice(0,2).every(x=>x.module.startsWith("P196Research82.")));
  check("runtime_descriptor_match",s.runtime.manifest_sha256===rt.runtime.manifest_sha256&&s.runtime.checker_commit===rt.runtime.checker_commit&&s.runtime.regular_file_count===rt.runtime.regular_file_count&&s.runtime.regular_file_count===4672);
  check("runtime_executable_pins",s.runtime.lean_sha256===rt.toolchain.lean.sha256&&s.runtime.checker_sha256===rt.toolchain.checker.sha256);
  const restore=input.runtime_schema_supplier.function;
  check("runtime_function_literal",input.runtime_schema_supplier.raw.includes(restore));
  for(const k of["checker_commit","p196_compilations","p196_replays","files"])check("runtime_manifest_key."+k,restore.includes('manifest["'+k+'"]')&&raw.includes('mf["'+k+'"]'));
  for(const k of["path","type","bytes","sha256","target"])check("runtime_member_key."+k,restore.includes('item["'+k+'"]'));
  check("runtime_regular_count",raw.includes('regular == rt["regular_file_count"] == 4672'));
  check("raw_manifest_unheld",input.review_boundary.raw_runtime_manifest_read===false);
  check("raw_ledger_unheld",input.review_boundary.raw_ledger_body_read===false);
  const limits=s.limits;
  check("limits1800",limits.overall_wall_seconds===1800&&limits.overall_cpu_seconds===1800);
  check("limits30_60_3",limits.compiler_version_wall_seconds===30&&limits.per_audit_wall_seconds===60&&limits.cleanup_wall_seconds===3);
  check("limits8GiB_one_thread",limits.virtual_memory_bytes===8589934592&&limits.threads===1&&limits.one_cpu===true&&limits.default_stack_unchanged===true);
  const required={
    safe_paths:'all(x not in ("", ".", "..") for x in p.parts)',nofollow:"os.O_RDONLY | os.O_NOFOLLOW",
    stat_guard:"stat_tuple(before) == stat_tuple(after_fd)",write_new:'path.open("xb")',
    root_repository:'os.environ.get("GITHUB_REPOSITORY") == REPOSITORY',
    one_cpu:"os.sched_setaffinity(0, {self.cpu})",one_thread:'"LEAN_NUM_THREADS": "1"',replay_one:'"KERNEL_REPLAY_JOBS": "1"',
    cpu_limit:"resource.RLIMIT_CPU",memory_limit:"resource.RLIMIT_AS",stack_unchanged:"# RLIMIT_STACK remains the inherited default.",
    process_remaining:"wall, cpu = self.remaining()",stage_timeout:"timeout = min(wall, stage_limit)",
    owned_session:"start_new_session=True",signal_mask:"signal.SIG_BLOCK",finally_cleanup:"# Cleanup is unconditional even if the process leader has already exited.",
    cleanup_group:"os.killpg(proc.pid, signal.SIGKILL)",cleanup_deadline:'deadline = time.monotonic() + self.limits["cleanup_wall_seconds"]',
    raw_stdout:'out_path, err_path = stage / "stdout.bin", stage / "stderr.bin"',raw_returncode:'"returncode": returncode',
    stderr_separate:'"stderr_used_for_version": False',strict_compiler:'stdout.decode("utf-8", errors="strict").strip() == self.scope["runtime"]["expected_version"]',
    no_recompile:'require(module not in self.objects, "Refusing to compile an existing object")',
    replay_only_new:'classification == "NEW_SOURCE" and module in self.objects',
    no_ledger:'"ledger_written": False',no_trace:'"trace_synthesized": False',
    forbid_original291:'origin.get("artifact_id") != scope["current291"]["forbidden_new_intake_artifact_id"]',
    root_work_outside_input:"not self.work.is_relative_to(self.inputs)",root_work_outside_runtime:"not self.work.is_relative_to(self.runtime)",
    stage_count:'len(self.stage_records) == (26 if self.mode == "REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES" else 22)',
    retain15:'"retained_accepted_objects": 15',no_supplier_credit:'"infrastructure_mathematical_endpoint_credit": 0'
  };
  for(const[name,text]of Object.entries(required))check("source_guard."+name,raw.includes(text));
  check("no_downloader_or_ref_import",!/^import (requests|urllib|http|socket|git)/m.test(raw)&&!/\b(?:gh api|git push|update_ref)\b/.test(raw));
  const status='        self.status = "SIX_NEW_STANDALONE_MODULES_EIGHT_FULL_ENDPOINTS_ACCEPTED"';
  const start=raw.indexOf('        self.compiler_observation("after-native")'),end=raw.indexOf(status);
  check("final_checks_before_budget",start>=0&&end>start&&raw.slice(start,end).includes("self.protected_unchanged(full=True)")&&raw.slice(start,end).includes("final_context = self.context_snapshot()"));
  check("final_remaining_immediate",raw.includes("        self.remaining()\n"+status));
  check("baseline_missing_final_remaining",!old.includes("        self.remaining()\n"+status));
  check("finding_corrected",input.finding.status==="CORRECTED_IN_SELECTED_SOURCE");
  const A=old.split("\n"),B=raw.split("\n");let copy=A.slice();
  for(const h of [...input.selected_delta].reverse()){
    const before=h.before===""?[]:h.before.split("\n"),after=h.after===""?[]:h.after.split("\n");
    eq("delta_before."+h.old_line,copy.slice(h.old_line-1,h.old_line-1+before.length),before);
    copy.splice(h.old_line-1,before.length,...after);
  }
  eq("delta_forward",copy,B);
  for(const h of input.selected_delta){
    const before=h.before===""?[]:h.before.split("\n"),after=h.after===""?[]:h.after.split("\n");
    eq("delta_after."+h.old_line,copy.slice(h.old_line-1,h.old_line-1+after.length),after);
    copy.splice(h.old_line-1,after.length,...before);
  }
  eq("delta_reverse",copy,A);
  check("delta_only_six_hunks",input.selected_delta.length===6&&input.selected_delta.map(x=>x.old_line).join(",")==="18,24,170,325,396,787");
  check("inactive_template",b.state==="UNBOUND_INACTIVE"&&b.source_commit===null&&b.base_commit===null&&b.run_id===null&&b.job_id===null&&b.input_origin===null);
  check("no_ledger_synthesis",s.ledger_written===false&&s.trace_synthesized===false&&s.canonical_verifier_invoked===false);
  const q=input.review_boundary;
  check("bounded_qualification",q.raw_actual291_receipts_read===4&&q.full_controller_read===true&&q.full_host_verdict===false&&q.full_mathematical_source_review===false&&q.historical_binary_custody_checked===false);
  for(const k of["native_execution","python_execution","controller_execution","provider_or_original_intake","ref_action","future_source_base_run_custody_bound"])check("boundary."+k,q[k]===false);

  identity("intermediate_budget_fixed",input.intermediate);identity("original_scope",input.original_scope);
  identity("original_last_audit",input.original_audit);identity("derived_execution_audit",input.execution_audit);
  const finalRow=s.targets[5],originalScope=JSON.parse(input.original_scope.raw),projection=JSON.parse(JSON.stringify(s));
  delete projection.targets[5].audit_print_suffix;delete projection.targets[5].audit_execution;
  eq("scope_only_two_execution_fields",projection,originalScope);
  check("last_original_audit_pin",finalRow.audit.git_blob==="f5d399dd9066b05cf4b9ef35d73e6b59ad941204");
  check("original_audit_has_no_print",!input.original_audit.raw.includes("#print axioms"));
  check("derived_audit_exact_suffix",input.execution_audit.raw===input.original_audit.raw+finalRow.audit_print_suffix);
  check("exact_print_endpoint",finalRow.audit_print_suffix==="\n#print axioms P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthDeparture.original88_retained_donor_sixth_departure_of_first_bit_zero\n");
  check("execution_audit_identity",id(input.execution_audit.raw).computed_git_blob===finalRow.audit_execution.git_blob&&id(input.execution_audit.raw).bytes===finalRow.audit_execution.bytes&&id(input.execution_audit.raw).sha256===finalRow.audit_execution.sha256);
  const allAudits=[...s.infrastructure,...s.targets];
  check("only_one_derived_audit",allAudits.filter(x=>Object.hasOwn(x,"audit_print_suffix")||Object.hasOwn(x,"audit_execution")).length===1);
  check("other_nine_literal",allAudits.filter(x=>x.module!==finalRow.module).length===9&&allAudits.filter(x=>x.module!==finalRow.module).every(x=>!Object.hasOwn(x,"audit_print_suffix")&&!Object.hasOwn(x,"audit_execution")));
  check("harness_appends_after_original_pin",raw.includes('body += row.get("audit_print_suffix", "").encode("utf-8")')&&raw.includes('require_identity(byte_identity(body), row.get("audit_execution", row["audit"]),'));
  check("audit_finding_closed",input.audit_finding.status==="CORRECTED_IN_SELECTED_SOURCE");

  const failed=checks.filter(x=>!x.passed);
  return{status:failed.length?"FAIL_BOUNDED_SOURCE_CHECKS":"PASS_BOUNDED_SOURCE_ONLY",checks:checks.length,failed,scope:{controller_sources_read:2,selected_source:id(raw).computed_git_blob,raw_actual291_receipts:4,selected_accepted_objects:15,infrastructure_modules:4,new_modules:6,new_full_endpoints:8,new_arguments:110,full_host_verdict:false,native_executed:false},qualification:q,results:checks};
}
