function reviewForwardFixture(args){
 "use strict";
 const {current,baseline,inverse,api,controller,manifest,bindings,contract,H}=args,checks=[],operations=[],apiBindings=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const count=(s,x)=>s.split(x).length-1;
 ck("current_fixture_pin",same(H.pin(current.text),inverse.current));
 ck("baseline_fixture_pin",same(H.pin(baseline.text),inverse.baseline));
 ck("exact_eight_operations",inverse.operations.length===8);
 let forward=baseline.text,reverse=current.text;
 for(const op of inverse.operations){
  ck("whole_old_pin:"+op.name,same(H.pin(op.old),op.old_pin));
  ck("whole_new_pin:"+op.name,same(H.pin(op.new),op.new_pin));
  ck("whole_old_unique:"+op.name,count(baseline.text,op.old)===1);
  ck("whole_new_unique:"+op.name,count(current.text,op.new)===1);
  ck("whole_old_offset:"+op.name,baseline.text.indexOf(op.old)===op.original_offset);
  forward=forward.replace(op.old,op.new);
  operations.push({name:op.name,reason:op.reason,old_pin:op.old_pin,new_pin:op.new_pin,original_offset:op.original_offset});
 }
 for(const op of [...inverse.operations].reverse())reverse=reverse.replace(op.new,op.old);
 ck("whole_forward_equal",forward===current.text);ck("whole_inverse_equal",reverse===baseline.text);
 ck("api_fixture_pin",same(api.fixture,current.pin));ck("api_controller_pin",same(api.controller,controller.pin));
 ck("api_own43",api.own.length===43);ck("api_controller33",api.retained_controller_functions.length===33);
 ck("whole_fixture_reconstruction",api.fixture_header.full+api.own.map(r=>r.full).join("")+api.fixture_footer.full===current.text);
 for(const [label,block] of [["fixture_header",api.fixture_header],["fixture_footer",api.fixture_footer],["controller_header",api.controller_header],["controller_footer",api.controller_footer]]){
  ck("section_pin:"+label,same(H.pin(block.full),block.pin));
  ck("section_full:"+label,(label.startsWith("fixture")?current.text:controller.text).includes(block.full));
 }
 const changedNames=new Set(inverse.operations.map(o=>/^\s*def (\w+)\(/.exec(o.new)[1]));
 let unchanged=0;
 for(const r of [...api.own,...api.retained_controller_functions]){
  const source=r.qualified_name.startsWith("controller.")?controller:current,b=H.utf8(source.text),fb=H.utf8(r.full);
  ck("api_source:"+r.qualified_name,same(r.source,source.pin));
  ck("api_reconstruct:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  ck("api_full_pin:"+r.qualified_name,same(H.pin(r.full),r.full_pin));
  ck("api_type_pin:"+r.qualified_name,same(H.pin(r.type),r.type_pin));
  ck("api_body_pin:"+r.qualified_name,same(H.pin(r.body),r.body_pin));
  ck("api_byte_interval:"+r.qualified_name,r.span.end_byte-r.span.start_byte===fb.length&&fb.every((x,i)=>b[r.span.start_byte+i]===x));
  if(!r.qualified_name.startsWith("controller.")&&!changedNames.has(r.qualified_name.split(".").at(-1))){
   ck("unchanged_fixture_function:"+r.qualified_name,count(baseline.text,r.full)===1);unchanged++;
  }
  apiBindings.push({qualified_name:r.qualified_name,source:r.source,span:r.span,full_pin:r.full_pin,type_pin:r.type_pin,body_pin:r.body_pin});
 }
 ck("unchanged35_complete_functions",unchanged===35);
 const ids=[...current.text.matchAll(/^    def test_(\d\d)_/gm)].map(m=>Number(m[1]));
 ck("fixed35_ids",same(ids,Array.from({length:35},(_,i)=>i+1)));
 ck("expected_tests35",api.fixture_header.full.includes("EXPECTED_TESTS = 35"));
 const own=n=>api.own.find(r=>r.qualified_name==="ControllerTests."+n)?.full;
 const main=api.own.find(r=>r.qualified_name==="fixtures.main").full;
 ck("main_count_gate",main.includes("suite.countTestCases() != EXPECTED_TESTS")&&main.includes("not result.skipped"));
 ck("main_source_binding",main.includes('"controller": C.pin_bytes((HERE/"controller.py").read_bytes())')&&main.includes('"tests": C.pin_bytes(Path(__file__).read_bytes())')&&main.includes('"restoration": C.pin_bytes((HERE/"RESTORATION.json").read_bytes())'));
 const t6=own("test_06_all_seven_envelope_schemas"),old6=inverse.operations.find(o=>o.name==="test_06_all_seven_envelope_schemas").old;
 ck("old06_complete_prefix_unchanged",t6.startsWith(old6));
 const oldList=old6.slice(old6.indexOf("changes = ["),old6.indexOf("for number, (name, target, field, value)"));
 const oldNegativeNames=[...oldList.matchAll(/\("([^"]+)",/g)].map(m=>m[1]);
 ck("old_forward_negative32",oldNegativeNames.length===32);
 const hs=t6.slice(t6.indexOf("history_changes = ("),t6.indexOf("self.assertEqual(len(history_changes), 28)"));
 const historyNames=[...hs.matchAll(/"([^"]+)"/g)].map(m=>m[1]);
 const expectedHistory=["descriptor","installed_original","foundation_overlap","subject_module","subject_source","subject_prior","previous_source","subject_commands","execution_bytes","stdout_bytes","duplicate_execution","missing_execution","missing_stdout","process_exit","process_unchanged","process_source","process_object","process_official","process_adoption","execution_descriptor","stdout_descriptor","historical_object","historical_axioms","stdout_count","stdout_axiom","stdout_identity","stdout_private","stdout_utf8"];
 ck("history28_exact_labels",same(historyNames,expectedHistory));
 for(const name of historyNames)ck("history_branch:"+name,t6.includes('== "'+name+'"')||name==="missing_execution"&&t6.includes('!= "missing_execution"')||name==="missing_stdout"&&t6.includes('!= "missing_stdout"')||["process_exit","process_unchanged","process_source","process_object","process_official","process_adoption"].includes(name));
 for(const attr of ["git_blob","api_json","run_process","decode_object","copy_original"])
  ck("history_mock_boundary:"+attr,t6.includes('mock.patch.object(C, "'+attr+'"'));
 ck("history_no_success_receipt_after_rejection",t6.includes('self.assertFalse((directory / "output" / "FORWARD_DIAGNOSTIC_HISTORY.json").exists())')&&t6.includes('self.assertEqual(list((directory / "output").iterdir()), [])'));
 ck("history_raw_bytes_retained",t6.includes('FORWARD_DIAGNOSTIC_EXECUTION.original.json')&&t6.includes('FORWARD_DIAGNOSTIC_STDOUT.original.txt'));
 ck("history_false_adoption",t6.includes('"historical_raw_object_installed": False')&&t6.includes('"producer_distribution_gap_resolved": False'));
 const t18=own("test_18_process_nonzero_is_preserved");
 const sc=t18.slice(t18.indexOf("scenarios = ("),t18.indexOf("for name, error in scenarios"));
 const scenarios=[...sc.matchAll(/\("([a-z_]+)",/g)].map(m=>m[1]);
 ck("audit_nine_paths",same(scenarios,["success","different","audit","axiom_set","chmod","comparison_write","keyboard","system","signal"]));
 ck("audit_actual_ast_block",t18.includes('node.body[0].value.func.id == "audit_axioms"')&&t18.includes('self.assertEqual(len(blocks), 1)')&&t18.includes('body=[copy.deepcopy(blocks[0])]'));
 for(const frag of ['"status": "MATCH" if identical else "DIFFERENT"','"producer_gap_resolved_for_identical_bytes": identical','"automatic_downstream_adoption": False','"BLOCKED_PENDING_IMPORT_CONSEQUENCE_REVIEW"','"PENDING_ORIGINAL_CUSTODY_AND_ROOT_BINDING"','retained.assert_called_once_with(','destination.unlink.assert_called_once_with()','self.assertNotIn(module, passed)','self.assertEqual(events, [("chmod", 0o444, False)])'])
   ck("audit_assertion:"+frag,t18.includes(frag));
 const hist=api.retained_controller_functions.find(r=>r.qualified_name==="controller.authenticate_forward_diagnostic_history").full;
 for(const frag of ['manifest["original_objects"] == []','not any(row["module"] == history["module"]','execution == history["execution"]','execution["exit_code"] == 0','execution["official_native_acceptance"] is False','audit_axioms(stdout, subject["module"], subject["axiom_commands"]) == history["axioms"]'])
   ck("history_controller_gate:"+frag,hist.includes(frag));
 ck("history_writes_after_all_gates",hist.indexOf('(output / "FORWARD_DIAGNOSTIC_EXECUTION.original.json").write_bytes')>hist.indexOf('"three exact historical source-bound axiom prints"'));
 const cm=api.retained_controller_functions.find(r=>r.qualified_name==="controller.main").full;
 ck("audit_chmod_before_pass_add",cm.indexOf("object_path.chmod(0o444)",cm.indexOf("audit = audit_axioms"))<cm.indexOf("passed.add(module)"));
 ck("audit_compare_written_before_pass_add",cm.indexOf('atomic_json(directory / "HISTORICAL_OBJECT_COMPARISON.json"')<cm.indexOf("passed.add(module)"));
 ck("audit_exact_historical_axioms",cm.includes('require(audit == PRIOR_FORWARD_DIAGNOSTIC["axioms"]'));
 ck("audit_interrupts_propagate",cm.includes('isinstance(error, (KeyboardInterrupt, SystemExit))')&&cm.includes('str(error).startswith("controller interrupted by signal ")'));
 const t12=own("test_12_one_selective_tar_stream"),restore=api.retained_controller_functions.find(r=>r.qualified_name==="controller.restore_foundation").full;
 ck("actual_count23_test",t12.includes('(23, 321, True)')&&t12.includes('(104, 321, False)')&&t12.includes('(23, 320, False)')&&t12.includes('(23, 322, False)'));
 ck("actual_count23_controller",restore.includes('inventory["selected_object_files"] == 23')&&restore.includes('status="EXACT_23_ORIGINALS_RESTORED", selected_objects=23'));
 ck("test10_scope_binding",own("test_10_frozen_metadata_scope").includes('len(C.validate_scope(manifest)), 23')&&own("test_10_frozen_metadata_scope").includes('len(manifest["original_objects"]), 0'));
 ck("test32_shared24",own("test_32_only_one_new_output_in_shared_24_module_root").includes('len(receipt["links"]), 24'));
 ck("test34_empty_selector",own("test_34_only_selected_official_originals_preserve_complete_metadata").includes('self.assertEqual(receipt["objects"], [])')&&own("test_34_only_selected_official_originals_preserve_complete_metadata").includes('self.assertEqual(list(C.SELECTED_OFFICIAL_MODULES), [])'));
 const t35=own("test_35_retained_text_roundtrip_caps_and_rejections"),emit=api.retained_controller_functions.find(r=>r.qualified_name==="controller.emit_retained_text").full;
 for(const suffix of ["BEGIN","PART","END"]){
  const marker="P196_ACTUAL_PREFIX_FORWARD_OFFICIAL_RETAINED_"+suffix+"_BASE64=";
  ck("retained_marker:"+suffix,t35.includes(marker)&&emit.includes(marker));
 }
 ck("retained_schema",t35.includes("p196-actual-prefix-forward-official-retained-text-parts-v1")&&emit.includes("p196-actual-prefix-forward-official-retained-text-parts-v1"));
 ck("case35_whole_pin_and_limits",t35.includes('self.assertEqual(b"".join(pieces), payload)')&&t35.includes('emitted.assert_not_called()')&&t35.includes('side_effect=AssertionError("over-limit read")'));
 const m=manifest.value;
 ck("exact_current_scope",m.subjects.length===1&&m.foundation_bundle.selected.length===23&&m.original_objects.length===0&&Object.keys(m.imports).length===24&&m.subjects[0].axiom_commands.length===3);
 ck("subject_unchanged_diagnostic",m.subjects[0].source.git_blob==="833866648ac7576893da7d2960736e2f97e4bd41"&&m.subjects[0].prior_status==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&m.subjects[0].source_changed===false);
 for(const [key,file] of [["fixture",current],["baseline_fixture",baseline],["controller",controller],["restoration",manifest],["contract",contract]])ck("binding:"+key,same(bindings.value[key],file.pin));
 ck("binding35",bindings.value.required_synthetic_cases===35);
 ck("binding_no_invocations",Object.values(bindings.value.action_boundary).every(v=>v===0));
 return {schema:"p196-forward-official-fixed35-independent-static-peer-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,failed:checks.filter(c=>!c.pass).length,own_functions:api.own.length,controller_functions:api.retained_controller_functions.length,whole_inverse_operations:operations.length,unchanged_functions:unchanged,cases:ids.length,old_forward_negatives:oldNegativeNames.length,new_history_negatives:historyNames.length,actual_audit_paths:scenarios.length},checks,operations,api_bindings:apiBindings,history_negative_names:historyNames,audit_paths:scenarios,qualification:"Whole text, API byte intervals, inverse, metadata and source semantics only. Python AST, fixtures, controller, native, host and original endpoints were not invoked. Existing554 core checks and180 template/parser checks are reused."};
}
