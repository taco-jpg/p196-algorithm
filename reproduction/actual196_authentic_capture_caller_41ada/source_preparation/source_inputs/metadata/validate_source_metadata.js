function validateNativeCaptureSourceMetadata(files, input, H) {
  const checks = [];
  const check = (name, ok, actual = null) => checks.push({name, pass: Boolean(ok), actual});
  const eq = (name, actual, expected) => check(name, JSON.stringify(actual) === JSON.stringify(expected), actual);
  const count = (s, part) => s.split(part).length - 1;
  const src = files["capture_native_call.py"];
  const encoder = files["reference/ice_sat.py.txt"];
  const normalizer = files["reference/normalize_capture.py.txt"];
  const contract = JSON.parse(files["consumer_contract.json"]);
  const plan = JSON.parse(files["preparation_plan.json"]);
  const checkpoint = JSON.parse(files["input_checkpoint.json"]);
  const correspondence = JSON.parse(files["source_correspondence.json"]);
  const literalNames = (text, name) => {
    const m = text.match(new RegExp("^" + name + " = \\{([\\s\\S]*?)^\\}", "m"));
    if (!m) return null;
    return [...m[1].matchAll(/"([^"]+)"/g)].map(x => x[1]).sort();
  };
  for (const row of input.files) {
    check("available_raw:" + row.path, typeof files[row.path] === "string");
    if (typeof files[row.path] === "string") eq("identity:" + row.path, H.identity(files[row.path]),
      {bytes: row.bytes, sha256: row.sha256, git_blob: row.git_blob});
  }
  for (const row of checkpoint.inputs) eq("frozen_input:" + row.path, H.identity(files[row.path]),
    {bytes: row.bytes, sha256: row.sha256, git_blob: row.git_blob});
  eq("current_source_plan_pin", plan.source, H.identity(src));
  eq("current_source_correspondence_pin", correspondence.source, H.identity(src));
  eq("consumer_contract_plan_pin", plan.consumer_contract, H.identity(files["consumer_contract.json"]));
  check("distinct_from_unavailable_draft", H.identity(src).sha256 !== checkpoint.historical_unavailable_draft.reported_sha256);
  check("unavailable_draft_not_reconstructed", checkpoint.historical_unavailable_draft.bytes_reconstructed === false &&
    checkpoint.historical_unavailable_draft.retrieval_attempts_by_this_agent === 0 && plan.legacy_draft_reconstructed === false);
  eq("normalizer_success_checks", literalNames(src, "SUCCESS_CHECKS"), literalNames(normalizer, "SUCCESS_CHECKS"));
  eq("consumer_success_checks", [...contract.normalizer_interface.required_success_checks].sort(), literalNames(src, "SUCCESS_CHECKS"));
  eq("success_check_count", literalNames(src, "SUCCESS_CHECKS").length, 12);
  eq("live_binding_fields", literalNames(src, "LIVE_BINDING_FIELDS"), literalNames(normalizer, "LIVE_BINDING_FIELDS"));
  eq("consumer_live_binding_fields", [...contract.authentication.required_live_binding_fields].sort(), literalNames(src, "LIVE_BINDING_FIELDS"));
  eq("caller_approval_fields", [...contract.authentication.approval_fields].sort(), literalNames(src, "APPROVAL_FIELDS"));
  eq("normalizer_transport_fields", [...contract.limits.transport_fields_match_normalizer].sort(), literalNames(normalizer, "TRANSPORT_FIELDS"));
  const learnerNames = [...encoder.matchAll(/^    def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map(m => m[1]);
  const declared = src.match(/LEARNER_METHODS = \(([\s\S]*?)\n\)/);
  eq("complete_native_method_inventory", [...declared[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]), learnerNames);
  eq("complete_native_method_count", learnerNames.length, 22);
  eq("consumer_code_fingerprint_names", contract.authentication.method_code_hashes,
    learnerNames.map(n=>"Learner."+n).concat(["IDPool.id","Solver.add_clause"]));
  for (const row of correspondence.native_methods) {
    eq("native_snippet_unique:" + row.name, count(encoder, row.original.text), 1);
    eq("native_snippet_pin:" + row.name, H.identity(row.original.text),
      {bytes:row.original.bytes, sha256:row.original.sha256, git_blob:row.original.git_blob});
    eq("native_snippet_line:" + row.name, encoder.slice(0,encoder.indexOf(row.original.text)).split("\n").length,row.original.first_line);
  }
  for (const row of correspondence.observation_sites) {
    check("observation_site:" + row.name, src.includes(row.required_source));
    if (row.event_literal) eq("one_event_constructor:" + row.name, count(src,row.event_literal),1);
  }
  const imports = [...src.matchAll(/^import ([a-z_][a-z_0-9]*)$/gm)].map(m=>m[1]);
  eq("only_declared_standard_library_imports", imports,
    ["builtins","collections","hashlib","itertools","json","marshal","platform","re","sys","threading","types"]);
  check("no_from_import", !/^from /m.test(src));
  check("no_dynamic_subject_execution_primitive", !/\b(?:eval|exec|compile|__import__)\s*\(/.test(src));
  check("no_learner_pool_solver_construction", !/\b(?:Learner|IDPool|Solver)\s*\(/.test(src));
  check("no_direct_solver_invocation", !/\.(?:solve|get_model|add_clause|delete)\s*\(/.test(src));
  check("no_direct_allocator_invocation", !/\.id\s*\(/.test(src));
  check("no_file_network_or_process_call", !/\b(?:open|Popen|urlopen|system)\s*\(|\.(?:read_text|write_text|write_bytes|read_bytes)\s*\(/.test(src));
  check("no_attribute_replacement", !/\b(?:setattr|delattr)\s*\(|(?:learner|self\.learner|pool)\.[A-Za-z_][A-Za-z_0-9]*\s*=(?!=)/.test(src));
  eq("single_original_target_invocation",count(src,"functions[method](learner, request)"),1);
  eq("no_native_call_retry_loop_site", count(src, "native_return = functions[method](learner, request)"), 1);
  const snippets = [
    ["whole_encoder_hash","len(encoder_source) == ENCODER_BYTES and\n         digest(encoder_source) == ENCODER_SHA256"],
    ["git_blob_hash",'hashlib.sha1(b"blob " + str(len(encoder_source)).encode("ascii") + b"\\0" +'],
    ["exact_class","type(cls) is type and type(learner) is cls and cls.__bases__ == (object,)"],
    ["exact_module","sys.modules.get(module.__name__) is module"],
    ["code_fingerprint","digest(marshal.dumps(function.__code__, marshal.version))"],
    ["method_global_identity","fn.__globals__ is vars(module) and fn.__code__.co_filename == origin"],
    ["no_instance_method_override","need(name not in vars(learner)"],
    ["native_bound_function","bound.__self__ is learner and bound.__func__ is fn"],
    ["existing_allocator","type(pool) is module.IDPool and \"id\" not in vars(pool)"],
    ["existing_solver","type(solver) is module.Solver and \"add_clause\" not in vars(solver)"],
    ["independent_caller_approval","digest(canonical_bytes(approval, 16384)) == sha(approval_sha256)"],
    ["exact_approved_request",'sha(approval["request_sha256"]) == digest(canonical_bytes('],
    ["exact_approved_objects",'approval["object_identities"] == object_ids'],
    ["live_binding_approval",'sha(approval["live_source_binding_sha256"])'],
    ["limits_approval",'sha(approval["capture_limits_sha256"])'],
    ["reject_reused_invocation",'approved["invocation_id"] not in _CONSUMED_INVOCATIONS'],
    ["consume_before_target",'_CONSUMED_INVOCATIONS.add(approved["invocation_id"])'],
    ["exclusive_owner_entry",'need(set(sys._current_frames()) == {owner}'],
    ["no_previous_hooks",'need(all(hook is None for hook in saved)'],
    ["preexisting_native_stack_rejected",'"capture_must_start_outside_native_call"'],
    ["exact_request_root",'frame.f_locals.get("w") is not self.request'],
    ["nested_call_parent",'"parent": None if parent is None else parent["row"]["id"]'],
    ["original_allocator_parent",'parent["name"] != "v" or frame.f_locals["obj"] is not parent["key"]'],
    ["original_get_return",'state["pool_calls"] != 1 or state["pool_return"] != value'],
    ["getter_current_pool",'dict.get(self.forward, key) != value'],
    ["append_owned_list",'getattr(function, "__self__", None) is not self.refs["cnf"]'],
    ["append_owned_frame",'frame.f_code is not self.functions["clause"].__code__'],
    ["append_exact_argument",'c = frame.f_locals["c"]'],
    ["append_position_and_identity",'len(cnf) != before + 1 or cnf[before] is not original_clause'],
    ["append_value_unchanged",'clause_values(cnf[before], self.limits) != values'],
    ["append_failure_ineligible",'self.fail("native_append_exception")'],
    ["native_exception_ineligible",'self.fail("native_frame_exception")'],
    ["handled_allocator_exception_boundary",'if name is None or name == "IDPool.id":'],
    ["profile_failure_ineligible",'self.fail("profile_observer_exception")'],
    ["owner_failure_ineligible",'self.fail("foreign_thread_observed")'],
    ["original_cnf_prefix",'final_cnf[:len(entry_cnf)] == entry_cnf'],
    ["original_clause_object_preservation",'final_clause_objects[i] is obj for i, obj in enumerate(entry_clause_objects)'],
    ["full_emitted_suffix",'tuple(values for values, _ in observer.emits)'],
    ["original_pool_order",'list(final_pool.items())[:len(entry_pool)] == list(entry_pool.items())'],
    ["exhaustive_pool_domain",'set(final_pool) == set(entry_pool) | {k for k, _, _ in observer.getters}'],
    ["cached_word_prefix_preserved",'final_words[:len(entry_words)] == entry_words'],
    ["original_acceptance_return",'final_pool.get(("accept", request)) == native_return'],
    ["all_native_calls_complete",'observer.started == observer.completed == len(observer.calls)'],
    ["all_getters_complete",'observer.get_returns == observer.pool_returns == len(observer.getters) =='],
    ["all_appends_complete",'observer.append_calls == observer.append_returns == observer.clause_returns =='],
    ["four_hooks_restore_loop",'for setter, old in ((sys.settrace, saved[1]), (sys.setprofile, saved[0]),'],
    ["thread_hooks_restore",'(threading.settrace, saved[3]), (threading.setprofile, saved[2])):'],
    ["hook_slots_verified",'sys.getprofile(), sys.gettrace(), threading.getprofile(), threading.gettrace()) == saved'],
    ["only_all_checks_eligible",'eligible = all(checks.values()) and set(checks) == SUCCESS_CHECKS'],
    ["first_getter_projection",'for k, v, _ in observer.getters:'],
    ["actual_final_row_index",'"final_pool_row": positions[k]'],
    ["raw_integer_string",'return {"kind": "integer", "decimal": str(value)}'],
    ["all_json_integer_strings",'if type(value) is int:\n        return str(value)'],
    ["preserve_boolean_null",'if value is None or type(value) in (str, bool):'],
    ["canonical_json",'sort_keys=True, separators=(",", ":")'],
    ["bounded_serialized_output",'if count + 1 > maximum:'],
    ["exact_trailing_lf",'return b"".join(chunks) + b"\\n"'],
    ["no_zero_literal",'need(all(x != 0 for x in result), "zero_cnf_literal")'],
    ["pool_transport_explicit_loss",'"omitted_original_rows": True'],
    ["capture_transport_explicit_loss",'"omitted_due_to_transport_limit": True'],
    ["native_exception_retained",'"native_return": native_return, "native_exception": native_exception'],
    ["lock_finally_release",'finally:\n        _CAPTURE_LOCK.release()']
  ];
  for (const [name,s] of snippets) check("source_literal:"+name,src.includes(s));
  check("consume_order",src.indexOf('_CONSUMED_INVOCATIONS.add(approved["invocation_id"])') < src.indexOf("native_return = functions[method](learner, request)"));
  check("entry_snapshot_before_target",src.indexOf("entry_rows, entry_pool, entry_top = pool_snapshot") < src.indexOf("native_return = functions[method](learner, request)"));
  check("restoration_before_final_snapshot",src.indexOf("hooks_restored = restoration_ok") < src.indexOf("final_cnf, final_clause_objects = cnf_snapshot"));
  const successfulRecord = src.slice(src.indexOf("        record = {\n"));
  for (const name of contract.normalizer_interface.required_capture_fields) check("normalizer_record_field:"+name,successfulRecord.includes('"'+name+'":'));
  for (const key of ["raw_letters","ordinary_center","typed_reversed_letters","terminal_slot"]) check("request_record_field:"+key,src.includes('"'+key+'":'));
  for (const key of ["method","states","request","entry","return_value","exception","native_call_started","native_call_completed"]) check("invocation_record_field:"+key,successfulRecord.includes('"'+key+'":'));
  for (const name of ["actual_checker_result","actual_lean_certificate","whole_encoder_equivalence","native_enablement"]) check("no_actual_claim:"+name,successfulRecord.includes('"'+name+'": None'));
  for (const name of ["capture_schema","pool_schema","successful_status"]) {
    const value=contract.normalizer_interface[name];
    check("normalizer_schema:"+name,src.includes('"'+value+'"') && normalizer.includes('"'+value+'"'));
  }
  const revised=JSON.parse(files["history/source_draft_0002/caller_binding_revision.json"]);
  let forward=files["history/source_draft_0002/capture_native_call.py.txt"];
  eq("caller_revision_parent",H.identity(forward),revised.parent);
  for(let i=0;i<revised.edits.length;i++){const e=revised.edits[i];eq("caller_edit_count:"+i,count(forward,e.from),e.count);forward=forward.split(e.from).join(e.to);}
  check("caller_revision_forward",forward===src,H.identity(forward));
  let inverse=src;
  for(let i=revised.edits.length-1;i>=0;i--){const e=revised.edits[i];eq("caller_inverse_count:"+i,count(inverse,e.to),e.count);inverse=inverse.split(e.to).join(e.from);}
  eq("caller_revision_inverse",H.identity(inverse),revised.parent);
  check("metadata_anchor_incident_retained",revised.author_construction_incident.actual===2);
  const requiredNulls=["expected_capture_method","expected_native_request","expected_existing_learner","expected_existing_pool","expected_runtime_source_binding","expected_caller_approval","expected_one_time_invocation_id","expected_native_runtime_limits","actual_capture","actual_pool_snapshot","actual_lean_certificate","actual_checker_receipt","lookup_full_acceptance","independent_source_review"];
  for(const name of requiredNulls)check("future_unbound:"+name,plan[name]===null);
  for(const name of ["python_calls","ast_calls","parser_calls","fixture_calls","learner_calls","encoder_calls","solver_calls","decoder_calls","compiler_calls","proof_calls","original_intake_calls","activation_calls","ref_mutations"])eq("zero_preparation_counter:"+name,plan[name],0);
  check("inert_source_status",plan.status==="SOURCE_ONLY_NO_CALLER_OR_RUNTIME_BOUND" && plan.source_only===true && plan.execution_authorized===false);
  check("no_semantic_or_full_cnf_acceptance",contract.scope_limits.whole_encoder_equivalence===false &&
    contract.scope_limits.actual_checker_result===null && contract.scope_limits.actual_lean_certificate===null &&
    contract.scope_limits.same_assignment_semantic_proof===null && contract.scope_limits.native_enablement===null);
  return {schema:"p196-authentic-native-capture-source-metadata-checks-v1",
    status:checks.every(x=>x.pass)?"PASS_SOURCE_TEXT_AND_METADATA_ONLY":"FAIL_SOURCE_TEXT_AND_METADATA_ONLY",
    source:H.identity(src),checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,
    subject_evaluated:false,python_parsed:false,fixture_executed:false,source_only:true,execution_authorized:false};
}
