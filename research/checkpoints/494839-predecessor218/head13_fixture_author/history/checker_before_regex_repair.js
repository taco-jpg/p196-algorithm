function checkCorrectedHead13Fixture(p, H) {
  const checks = [];
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const check = (name, ok) => { checks.push({name, pass:!!ok}); if (!ok) throw new Error(name); };
  function defs(t, allowed) {
    const a = [...t.matchAll(/^( *)def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)]
      .map(m=>({name:m[2], start:m.index, indent:m[1].length})).filter(x=>allowed.includes(x.indent));
    return a.map((x,i)=>{
      const following=a.slice(i+1).find(y=>y.indent<=x.indent);
      let end=following?following.start:t.length;
      const footer=t.indexOf('\nif __name__ ==',x.start);
      if(footer>=0 && footer+1<end) end=footer+1;
      const full=t.slice(x.start,end), header=full.match(/^(?: {4})?def [\\s\\S]*?\\):\\n/);
      check("header:"+x.name, !!header);
      const line=header[0].length-1;
      return {...x,end,full,type:full.slice(0,line),separator:"\n",body:full.slice(line+1)};
    });
  }
  for(const [name,x] of Object.entries(p.inputs)) check("whole_input:"+name,same(H.pin(x.text),x.pin));
  const old=defs(p.inputs.baseline.text,[0,4]), now=defs(p.inputs.source.text,[0,4]);
  const called=defs(p.inputs.controller.text,[0]);
  check("definition_names",same(old.map(x=>x.name),now.map(x=>x.name)));
  const tests=now.filter(x=>/^test_\d+_/.test(x.name));
  check("fixed37",tests.length===37 && tests.every((x,i)=>x.name.startsWith("test_"+String(i+1).padStart(2,"0")+"_")));
  check("expected_tests_constant",p.inputs.source.text.includes("EXPECTED_TESTS = 37\n"));
  for(const x of old) {
    const y=now.find(r=>r.name===x.name);
    if(!["test_10_frozen_metadata_scope","test_36_native33_selected_two_complete_history"].includes(x.name))
      check("unchanged:"+x.name,x.full===y.full);
  }
  let forward=p.inputs.baseline.text;
  for(const r of [...p.inverse.regions].sort((a,b)=>b.original_start-a.original_start)){
    check("inverse_before:"+r.name,forward.slice(r.original_start,r.original_start+r.before.length)===r.before);
    forward=forward.slice(0,r.original_start)+r.after+forward.slice(r.original_start+r.before.length);
  }
  check("whole_forward",forward===p.inputs.source.text);
  let reverse=p.inputs.source.text;
  for(const r of [...p.inverse.regions].sort((a,b)=>b.current_start-a.current_start)){
    check("inverse_after:"+r.name,reverse.slice(r.current_start,r.current_start+r.after.length)===r.after);
    reverse=reverse.slice(0,r.current_start)+r.before+reverse.slice(r.current_start+r.after.length);
  }
  check("whole_reverse",reverse===p.inputs.baseline.text);
  const method=now.find(x=>x.name==="test_36_native33_selected_two_complete_history").full;
  const scope=now.find(x=>x.name==="test_10_frozen_metadata_scope").full;
  check("current_prior_statuses",scope.includes('"OFFICIAL_COMPILE_FAILED"') && scope.includes('"BLOCKED_BY_FAILED_SUBJECT"') && !scope.includes('"NOT_INVOKED"'));
  check("fourth_argument_positive",method.includes("C.authenticate_subject_history(manifest, history, original, prior_head13)"));
  check("fourth_argument_existing_negatives",method.includes("C.authenticate_subject_history(bm, bh, bo, prior_head13)"));
  check("fourth_argument_prior_negatives",method.includes("C.authenticate_subject_history(bm, bh, original, pm)"));
  check("actual_prior_positive",method.includes("C.authenticate_prior_head13_attempt(manifest, history, prior_head13)"));
  check("actual_prior_negatives",method.includes("C.authenticate_prior_head13_attempt(bm, bh, pm)"));
  check("boolean_negatives_flip",method.includes("saved[key] = not saved[key]"));
  for(const field of ["planned_current_source_first_invocations","planned_observed_failure_repair_invocations"])
    check("new_history_count:"+field,method.includes('"'+field+'": 1,'));
  check("receipt_v2",method.includes('"p196-head25-thirteen-cover-two-subject-history-authentication-v2"'));
  check("immutable_prior_metadata",method.includes("self.assertEqual(prior_head13, before_prior_head13)"));
  for(const helper of ["git_blob","api_json","bounded_gzip","decode_object","copy_original","read_foundation_tar","run_process","git_read","download_toolchain"])
    check("denied_helper:"+helper,method.includes('mock.patch.object(C, "'+helper+'", side_effect=AssertionError('));
  check("denied_urlopen",method.includes('mock.patch.object(C.urllib.request, "urlopen", side_effect=AssertionError('));
  check("denied_popen",method.includes('mock.patch.object(C.subprocess, "Popen", side_effect=AssertionError('));
  const priorNames=["PRIOR_HEAD13_RESULT.json","PRIOR_HEAD13_AUTHENTICATION.json","PRIOR_HEAD13_DIAGNOSTICS.json","PRIOR_HEAD13_CUSTODY_HANDOFF.json","PRIOR_HEAD13_PUBLICATION.json"];
  const manifest=JSON.parse(p.inputs.restoration.text), contract=JSON.parse(p.inputs.contract.text), history=JSON.parse(p.inputs.history.text);
  check("restoration_count",manifest.required_synthetic_cases===37);
  check("scope",same(manifest.scope,contract.scope));
  check("subject_history_binding",same(manifest.subject_history,history));
  check("five_file_names",same(Object.keys(contract.prior_head13_verification.metadata_bindings).sort(),priorNames.slice().sort()));
  for(const name of priorNames){
    check("metadata_pin:"+name,same(p.inputs[name].pin,contract.prior_head13_verification.metadata_bindings[name]));
    check("metadata_stage:"+name,manifest.stage_needs.required_aliases.includes(name));
    check("metadata_fixture:"+name,method.includes('"'+name+'"'));
  }
  check("all_five_loaded_and_verified",method.includes("for filename, expected in C.PRIOR_HEAD13_METADATA_PINS.items():") && method.includes('C.verify_bytes(raw, expected, "fixture prior Head13 metadata " + filename)'));
  const labels=[...method.match(/prior_changes = \(([\s\S]*?)\)\n/)[1].matchAll(/"([^"]+)"/g)].map(m=>m[1]);
  check("39_prior_rejections",labels.length===39&&new Set(labels).size===39);
  for(const name of labels.slice(0,-1)) check("variant_handler:"+name,method.includes('change == "'+name+'"'));
  check("last_variant_handler",labels.at(-1)==="publication_canonical"&&method.includes('pp["canonical_acceptance"] = True'));
  check("deep_semantic_status_variants",method.includes('if change in ("failed_returncode", "failed_object", "blocked_execution", "blocked_dependency"):')&&method.includes('prior["original_subject_records"] = copy.deepcopy(rows)'));
  for(const name of ["test_12_one_selective_tar_stream","test_18_process_nonzero_is_preserved","test_21_axiom_identity_and_private_names","test_22_axiom_rejections","test_37_forward_official_same_object_metadata_only"])
    check("regression_whole:"+name,old.find(x=>x.name===name).full===now.find(x=>x.name===name).full);
  check("current_history_signature",called.find(x=>x.name==="authenticate_subject_history").type==="def authenticate_subject_history(manifest, history, original, prior_head13):");
  check("prior_authenticator_signature",called.find(x=>x.name==="authenticate_prior_head13_attempt").type==="def authenticate_prior_head13_attempt(manifest, history, metadata):");
  check("no_extra_case",p.inverse.changed_cases.join(",")==="10,36");
  return {schema:"p196-head13-corrected37-source-static-comparison-v1",status:"STATIC_PASS_FIXTURE_NOT_INVOKED",
    checks,counts:{checks:checks.length,passed:checks.length,failed:0,fixture_definitions:now.length,controller_definitions:called.length,case_ids:37,unchanged_cases:35,new_prior_rejection_variants:labels.length},
    own:now,called,prior_rejection_variants:labels,
    invocations:{fixture:0,controller:0,AST:0,native:0,network_endpoints:0,raw_payload_reads:0}};
}
