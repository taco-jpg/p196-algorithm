function verifyGuarded35Component(input, U) {
  const checks = [];
  function check(name, ok, detail) {
    checks.push({name, pass: !!ok, ...(detail === undefined ? {} : {detail})});
    if (!ok) throw new Error("guarded35: " + name);
  }
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const identity = raw => U.rawIdentity(U.utf8Encode(raw, U.LIMITS.logical_record_bytes));
  const pin = r => ({bytes:r.bytes, sha256:r.sha256, git_blob:r.computed_git_blob || r.git_blob});
  const inv = input.inverse;
  check("input_schema", input.schema === "p196-guarded35-focused-author-input-v1");
  check("complete_inverse_schema", inv.schema === "p196-guarded35-complete-component-inverse-v1");
  const pool = new Map();
  for (const entry of inv.pool) {
    check("pool_identity_" + entry.id, !pool.has(entry.id) && same(identity(entry.body),entry.identity));
    pool.set(entry.id,entry);
  }
  const body = r => {
    const e=pool.get(r.body_ref);
    if (!e || !same(e.identity,r.identity)) throw new Error("Unresolved full body");
    return e.body;
  };
  function jsonEdit(raw, s, reverse) {
    const obj=JSON.parse(raw), parts=s.pointer.slice(1).split("/");
    let at=obj;
    for(const p of parts.slice(0,-1)) at=at[p];
    const key=parts[parts.length-1], present=Object.prototype.hasOwnProperty.call(at,key);
    const oldPresent=reverse?s.after_present:s.before_present;
    const newPresent=reverse?s.before_present:s.after_present;
    const oldValue=reverse?s.after:s.before, newValue=reverse?s.before:s.after;
    if(present!==oldPresent || (present && !same(at[key],oldValue))) throw new Error("JSON inverse boundary");
    if(newPresent) at[key]=newValue; else delete at[key];
    return JSON.stringify(obj,null,2)+"\n";
  }
  function apply(raw,s,reverse) {
    const beforeId=reverse?s.after_identity:s.before_identity;
    const afterId=reverse?s.before_identity:s.after_identity;
    if(!same(identity(raw),beforeId)) throw new Error("Stage before identity");
    let next;
    if(s.kind==="json_field") next=jsonEdit(raw,s,reverse);
    else if(s.kind==="text_span") {
      const old=reverse?s.after:s.before, fresh=reverse?s.before:s.after;
      if(raw.slice(s.offset,s.offset+old.length)!==old) throw new Error("Text inverse boundary");
      next=raw.slice(0,s.offset)+fresh+raw.slice(s.offset+old.length);
    } else throw new Error("Unknown inverse kind");
    if(!same(identity(next),afterId)) throw new Error("Stage after identity");
    return next;
  }
  const files = new Map();
  for(const f of inv.files) {
    const before=body(f.before), after=body(f.after);
    let forward=before;
    for(const s of f.stages) forward=apply(forward,s,false);
    let reverse=after;
    for(const s of [...f.stages].reverse()) reverse=apply(reverse,s,true);
    check("complete_both_directions_" + f.path.split("/").pop(), forward===after && reverse===before);
    if(files.has(f.path)) throw new Error("Duplicate destination");
    files.set(f.path,f);
  }
  const get = suffix => {
    const rows=inv.files.filter(f=>f.path.endsWith("/"+suffix));
    if(rows.length!==1) throw new Error("Ambiguous path "+suffix);
    return rows[0];
  };
  const cf=get("fresh2.py"), sf=get("scope.json"), bf=get("run-binding.inactive.json");
  const code=body(cf.after), oldCode=body(cf.before);
  const scope=JSON.parse(body(sf.after)), oldScope=JSON.parse(body(sf.before));
  const binding=JSON.parse(body(bf.after)), oldBinding=JSON.parse(body(bf.before));
  check("selected_controller_936a", identity(code).computed_git_blob==="936a1ce48fe5bc2abc098cdfaf214c7c12cbe5be");
  check("selected_scope_0aae", identity(body(sf.after)).computed_git_blob==="0aae9631a97af8a1fb6cc6901bb700467e323ddb");
  check("selected_binding_1240", identity(body(bf.after)).computed_git_blob==="124036f4c936487e5b6ddef0156f09983c023001");
  check("baseline_controller_b4e299", identity(oldCode).computed_git_blob==="b4e2995be267cdf4e78021758f8340a33b4337f2");
  check("ten_complete_files", inv.files.length===10 && inv.pair_count===10 && input.runtime_files.length===10);
  check("twenty_declared_stages", inv.stage_count===20 && inv.position_count===20 && inv.files.reduce((n,f)=>n+f.stages.length,0)===20);
  check("six_controller_edits_only", same(cf.stages.map(s=>s.label),[
    "scope_pin","full19_full8_full8_and_source_query_contract","guarded35_scope_counts",
    "compile_query_subset_full_audit_authority","success_status","acceptance_endpoint_and_argument_counts"]));
  check("eight_scope_fields_only", same(sf.stages.map(s=>s.pointer),[
    "/status","/counts/new_full_endpoints","/counts/explicit_arguments","/targets",
    "/dependency_closure","/fixed_input_files","/qualification","/guarded35_contract"]));
  check("two_binding_pins_only", same(bf.stages.map(s=>s.pointer),["/controller_record","/scope_record"]));
  check("runtime_inventory_all_exact", input.runtime_files.every(r=>{
    const f=files.get(r.path); return f && r.body_ref===f.after.body_ref && same(r.identity,f.after.identity);
  }));
  const changedScopeKeys=new Set(["status","counts","targets","dependency_closure","fixed_input_files","qualification","guarded35_contract"]);
  check("all_other_scope_fields_literal", Object.keys(oldScope).filter(k=>!changedScopeKeys.has(k)).every(k=>same(scope[k],oldScope[k])));
  check("complete_admitted25_context_literal", same(scope.parent_context,oldScope.parent_context) && Object.keys(scope.parent_context).length===60 && scope.parent_contract.modules.length===25);
  check("only_endpoint_argument_counts_change", Object.keys(oldScope.counts).every(k=>same(scope.counts[k],k==="new_full_endpoints"?3:k==="explicit_arguments"?35:oldScope.counts[k])));
  check("retained25_60_initial64_final27_66", scope.counts.retained_parent_objects===25 && scope.counts.retained_parent_context_files===60 && scope.counts.initial_context_files===64 && scope.counts.final_context_objects===27 && scope.counts.final_context_files===66);
  check("two_triples_six_native_stages", scope.counts.native_stages===6 && scope.counts.source_compiles===2 && scope.counts.same_object_replays===2 && scope.counts.full_audit_files===2);
  check("full19_8_8_arities", same(scope.targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[19],[8,8]]));
  check("two_targets_three_endpoints_35", scope.targets.length===2 && scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===3 && scope.targets.flatMap(t=>t.full_statements).reduce((n,s)=>n+s.explicit_arguments,0)===35);
  check("no_infrastructure_build", scope.infrastructure.length===0 && scope.counts.infrastructure_compiles===0 && scope.counts.accepted_dependency_compiles===0 && scope.counts.accepted_dependency_replays===0);
  check("foundation_only_source_dependency", scope.dependency_closure.length===1 && same(scope.dependency_closure[0],oldScope.dependency_closure[0]) && scope.dependency_closure[0].module==="P196.Foundations.LychrelDigitSums");
  const expected=[
    ["1cc7d4759a49c18c400ad5b9deb98e1bc72a5990","ec071cf8f53167a96ff441360b94c6be3bebfeb2"],
    ["cef1a9a9cf6960ee54e21b123230095cb0172397","726b1e45ecf74a3c318567907eb3b0eeeac8bd7e"]
  ];
  function callerNames(header) {
    let names=[], start=header.indexOf("\n");
    for(let i=start;i<header.length;i++){
      if(header[i]==="("){
        let j=i+1,d=1;
        for(;j<header.length && d;j++){if(header[j]==="(")d++;if(header[j]===")")d--;}
        const group=header.slice(i+1,j-1), k=group.indexOf(":");
        if(k<0) throw new Error("Non-binder caller group");
        names.push(...group.slice(0,k).trim().split(/\s+/));i=j-1;
      } else if(header[i]===":") break;
    }
    return names;
  }
  for(const [i,row] of scope.targets.entries()){
    const sourceFile=get(row.source.path), auditFile=get(row.audit.path);
    const src=body(sourceFile.after), aud=body(auditFile.after);
    check("literal_source_and_audit_" + i, identity(src).computed_git_blob===expected[i][0] && identity(aud).computed_git_blob===expected[i][1] && same(sourceFile.copied_from,identity(src)) && same(auditFile.copied_from,identity(aud)));
    check("source_audit_scope_pins_" + i, same(pin(identity(src)),pin(row.source)) && same(pin(identity(aud)),pin(row.audit)) && same(pin(row),pin(row.source)));
    check("new_context_paths_" + i, !(row.context_source in scope.parent_context) && !(row.context_object in scope.parent_context) && !(row.context_audit in scope.parent_context) && !scope.parent_contract.modules.includes(row.module));
    check("literal_foundation_import_" + i, same([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),row.imports) && same(row.imports,["P196.Foundations.LychrelDigitSums"]));
    check("no_source_axiom_query_" + i, row.source_axiom_endpoints.length===0 && !/^#print axioms\b/m.test(src));
    check("complete_full_audit_queries_" + i, same([...aud.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),row.endpoints) && same(row.endpoints,row.full_statements.map(s=>s.endpoint)));
    check("no_hole_or_added_axiom_" + i, !/\b(?:sorry|admit|axiom|native_decide)\b/.test(src));
    check("literal_source_options_" + i, ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(v=>src.includes(v)&&aud.includes(v)));
    check("source_native_status_unclaimed_" + i, row.classification==="NEW_SOURCE" && row.source_native_acceptance===null);
    for(const [j,s] of row.full_statements.entries()){
      const name=s.endpoint.split(".").pop();
      check("full_source_and_imported_type_" + i+"_"+j, src.split(s.public_header+" := by").length===2 && aud.split(s.full_header+s.header_delimiter).length===2 && s.full_header==="example"+s.public_header.slice(("theorem "+name).length)+" " && s.header_delimiter===":= by");
      check("complete_exact_call_" + i+"_"+j, aud.split(s.full_call).length===2 && same(s.full_call.trim().split(/\s+/),[s.endpoint,...s.argument_names]));
      check("explicit_caller_arguments_" + i+"_"+j, same(callerNames(s.public_header),s.argument_names) && s.argument_names.length===s.explicit_arguments);
    }
  }
  check("literal_forward_thirteen_guard", scope.targets[1].full_statements[0].public_header.includes("(hNext : nextColumns h W 4=13)") && scope.targets[1].full_statements[0].argument_names.at(-1)==="hNext");
  check("excluded_consumers_not_in_targets", scope.guarded35_contract.excluded_future_consumers.length===2 && !scope.targets.some(t=>t.endpoints.some(e=>/\br8\b/.test(e))) && scope.targets.flatMap(t=>t.full_statements).every(s=>s.explicit_arguments!==17));
  check("four_source_audit_inputs_exact", same(scope.fixed_input_files,scope.targets.flatMap(t=>[t.source,t.audit].map(r=>({path:r.path,record:pin(r)})))));
  const helperBodies={};
  for(const h of scope.helpers){
    const f=get(h.path), raw=body(f.after);helperBodies[h.path]=raw;
    check("unchanged_helper_" + h.path, body(f.before)===raw && f.stages.length===0 && same(pin(identity(raw)),h.record));
  }
  const engine=helperBodies["helpers/standalone_gate.py"];
  check("literal_engine_c7b3", identity(engine).computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  check("strict_warning_flags_retained", engine.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]'));
  check("strict_all_printed_endpoint_parser", engine.includes('require(set(values) == set(expected), "Incomplete or unexpected printed axioms")') && engine.includes('require(all(set(x) <= set(allowed) for x in values.values()), "Disallowed axiom")'));
  check("full_audit_endpoint_authority", engine.includes('expected_prints = [s["endpoint"] for s in row["full_statements"]]') && code.includes('set(observations["audit"]) == set(row["endpoints"])'));
  check("kernel_replay_before_each_admission", code.indexOf('for kind in ("compile", "replay", "audit"):')<code.indexOf('self.accepted[row["module"]] =') && engine.includes('command = [str(self.checker), "-v", module]') && engine.includes('require(integrity_error is None, "Native stage rejected: " + name)'));
  check("strict_dependency_checks_unchanged", engine.includes('require(module in self.objects, "Missing compiled direct import: " + module)') && engine.includes('require(fresh is None or module in self.accepted, "Fresh dependency not fully accepted")'));
  check("complete_audit_lists_retained_in_acceptance", code.includes('"observed_axioms": observations["audit"]') && !code.includes('"observed_axioms": observations["compile"]'));
  check("declared_empty_query_subset", code.includes('name: observations["audit"][name] for name in row["source_axiom_endpoints"]') && code.includes('Empty compile observations mean no source axiom query, not an axiom-free theorem.'));
  check("not_axiom_free_claim", scope.guarded35_contract.empty_compile_observation_means==="NO_SOURCE_AXIOM_QUERY_NOT_AN_AXIOM_FREE_THEOREM" && scope.guarded35_contract.all_full_audit_endpoints_required && scope.guarded35_contract.same_object_kernel_replay_required_before_admission);
  check("allowed_standard_axioms_literal", same(scope.allowed_axioms,["Classical.choice","Quot.sound","propext"]) && same(scope.allowed_axioms,oldScope.allowed_axioms));
  check("finite_resource_caps_literal", same(scope.limits,oldScope.limits) && scope.limits.overall_wall_seconds===1800 && scope.limits.overall_cpu_seconds===1800 && scope.limits.per_audit_wall_seconds===60 && scope.limits.one_cpu===true);
  check("no_unrelated_attempt_debit", scope.guarded35_contract.prior_native_attempts_for_these_targets===0 && scope.guarded35_contract.unrelated_N4_or329_debits_applied===false && !/^\s+def remaining\(/m.test(code.slice(code.indexOf("class FreshTwo"),code.indexOf("\ndef main"))));
  check("accepted_proof_replays_not_added", scope.accepted_prefix_native_runs===0 && scope.counts.accepted_dependency_replays===0 && code.includes('"retained_prefix_replays": 0'));
  check("receipt_scope_three_35", code.includes('"fresh_full_endpoint_count": 3') && code.includes('"fresh_explicit_arguments": 35') && code.includes('TWO_NEW_MODULES_THREE_FULL_ENDPOINTS35_ACCEPTED'));
  check("binding_controller_scope_propagation", same(binding.controller_record,pin(identity(code))) && same(binding.scope_record,pin(identity(body(sf.after)))));
  check("all_non_pin_binding_fields_literal", Object.keys(oldBinding).filter(k=>!["controller_record","scope_record"].includes(k)).every(k=>same(binding[k],oldBinding[k])));
  check("future_authority_null", ["source_commit","base_commit","run_id","job_id","attempt","root_input_review"].every(k=>binding[k]===null) && scope.future_compact_authority===null && scope.future_current_execution===null && Object.values(input.future_authority).every(v=>v===null));
  check("future_carrier_null", ["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record","primary_binding_record","root_custody_review"].every(k=>binding.compact_parent[k]===null));
  check("inactive_fail_closed_before_preparation", code.indexOf("check_binding(binding, spec)")<code.indexOf("prepared = CompactInput(spec, binding)") && binding.state==="INACTIVE_SOURCE_ONLY_FUTURE_COMPACT25_UNBOUND");
  check("no_host_or_workflow_added", input.runtime_files.every(f=>!/\.(yml|yaml)$/.test(f.path)) && input.native_actions===0 && input.provider_actions===0 && input.ref_actions===0);
  check("no_old_suite_reexecution", input.baseline_suite_reexecutions===0 && input.accepted_proof_replays===0 && input.actual_new_compiler_results===null);
  return {schema:"p196-guarded35-focused-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_NATIVE_EXECUTION",
    checks_passed:checks.length,checks_failed:0,scope:{new_modules:2,full_endpoints:3,explicit_arguments:35,native_stages:6,initial_context_files:64,final_context_objects:27,final_context_files:66},
    inverse:{pairs:10,stages:20,positions:20},native_execution:false,python_or_ast_execution:false,
    accepted_proof_suite_reexecution:false,checks};
}
