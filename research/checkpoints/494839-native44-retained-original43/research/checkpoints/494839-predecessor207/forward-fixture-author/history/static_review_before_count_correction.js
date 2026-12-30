function reviewForwardFixture(inputs, pin, utf8) {
  "use strict";
  const checks = [];
  function check(name, ok, details) {
    checks.push({name, pass: Boolean(ok), ...(details === undefined ? {} : {details})});
    if (!ok) throw new Error("static author check: " + name);
  }
  const {baseline, current, controller, restoration, contract, inverse} = inputs;
  const manifest = JSON.parse(restoration.text), scopeContract = JSON.parse(contract.text);
  for (const [name, doc] of Object.entries({baseline, current, controller, restoration, contract}))
    check(name + ":whole_three_pins", JSON.stringify(pin(doc.text)) === JSON.stringify(doc.pin), doc.pin);
  function fixtureUnits(text) {
    const starts = [...text.matchAll(/^    def ([A-Za-z_]\w*)\(/gm)].map(m => ({name:m[1], start:m.index}));
    const main = text.indexOf("\ndef main():") + 1;
    check("fixture:main_present:" + pin(text).git_blob, main > 0);
    return starts.map((r,i) => ({...r, end:i+1<starts.length?starts[i+1].start:main,
      text:text.slice(r.start,i+1<starts.length?starts[i+1].start:main)})).concat([{
        name:"main",start:main,end:text.indexOf('if __name__ == "__main__":',main),
        text:text.slice(main,text.indexOf('if __name__ == "__main__":',main))}]);
  }
  const oldUnits = fixtureUnits(baseline.text), newUnits = fixtureUnits(current.text);
  check("fixture:44_whole_functions", oldUnits.length===44 && newUnits.length===44);
  const oldTests=oldUnits.filter(r=>/^test_\d\d_/.test(r.name)), newTests=newUnits.filter(r=>/^test_\d\d_/.test(r.name));
  check("fixture:fixed35",oldTests.length===35 && newTests.length===35);
  check("fixture:all35_numeric_identities",JSON.stringify(oldTests.map(r=>r.name.slice(5,7)))===JSON.stringify(newTests.map(r=>r.name.slice(5,7))));
  const oldMap=Object.fromEntries(oldUnits.map(r=>[r.name,r])), newMap=Object.fromEntries(newUnits.map(r=>[r.name,r]));
  const operations=inverse.operations;
  check("inverse:eight_whole_method_operations",operations.length===8);
  let forward=baseline.text;
  for (const op of operations) {
    check("inverse:old_whole_pin:"+op.name,JSON.stringify(pin(op.old))===JSON.stringify(op.old_pin));
    check("inverse:new_whole_pin:"+op.name,JSON.stringify(pin(op.new))===JSON.stringify(op.new_pin));
    check("inverse:old_unique:"+op.name,forward.split(op.old).length===2);
    check("inverse:old_offset:"+op.name,baseline.text.slice(op.original_offset,op.original_offset+op.old.length)===op.old);
    forward=forward.replace(op.old,op.new);
  }
  check("inverse:complete_forward",forward===current.text);
  let reverse=current.text;
  for(const op of operations.slice().reverse()) {
    check("inverse:new_unique:"+op.name,reverse.split(op.new).length===2);
    reverse=reverse.replace(op.new,op.old);
  }
  check("inverse:complete_reverse",reverse===baseline.text);
  const changed=new Set(operations.map(x=>x.name));
  let unchanged=0;
  for(const old of oldUnits) {
    const name=old.name==="test_32_only_one_new_output_in_shared_25_module_root"
      ?"test_32_only_one_new_output_in_shared_24_module_root":old.name;
    check("function:retained_identity:"+old.name,Boolean(newMap[name]));
    if(!changed.has(old.name)) {
      check("function:byte_exact_unchanged:"+old.name,newMap[name].text===old.text);
      unchanged++;
    }
  }
  check("functions:36_unchanged_including_main",unchanged===36);
  check("header:exact",current.text.slice(0,newUnits[0].start)===baseline.text.slice(0,oldUnits[0].start));
  check("footer:exact",current.text.slice(newMap.main.end)===baseline.text.slice(oldMap.main.end));
  check("case06:complete_old_body_prefix",newMap.test_06_all_seven_envelope_schemas.text.startsWith(oldMap.test_06_all_seven_envelope_schemas.text));
  check("case06:old32_negative_records",oldMap.test_06_all_seven_envelope_schemas.text.split("        changes = [")[1].split("        ]")[0].match(/^\s+\("/gm).length===32);
  const historyBody=newMap.test_06_all_seven_envelope_schemas.text.split("        history_changes = (")[1].split(")\n")[0];
  check("case06:28_new_history_negatives",(historyBody.match(/"[^"]+"/g)||[]).length===28);
  for(const name of ["git_blob","api_json","run_process","decode_object","copy_original"])
    check("case06:history_mock:"+name,newMap.test_06_all_seven_envelope_schemas.text.includes('mock.patch.object(C, "'+name+'", side_effect=AssertionError("no history'));
  check("case06:actual_history_helper",newMap.test_06_all_seven_envelope_schemas.text.includes("C.authenticate_forward_diagnostic_history(manifest, gate, output)"));
  check("case18:actual_AST_block_selector",newMap.test_18_process_nonzero_is_preserved.text.includes('node.body[0].value.func.id == "audit_axioms"'));
  for(const literal of ["success","different","audit","axiom_set","chmod","comparison_write","keyboard","system","signal"])
    check("case18:actual_path:"+literal,newMap.test_18_process_nonzero_is_preserved.text.includes('("'+literal+'",'));
  for(const literal of ["MATCH","DIFFERENT","PENDING_ORIGINAL_CUSTODY_AND_ROOT_BINDING","BLOCKED_PENDING_IMPORT_CONSEQUENCE_REVIEW",
    "automatic_downstream_adoption","producer_gap_resolved_for_identical_bytes","historical_object_comparison"])
    check("case18:comparison_contract:"+literal,newMap.test_18_process_nonzero_is_preserved.text.includes(literal)&&controller.text.includes(literal));
  check("case18:chmod_before_passed",newMap.test_18_process_nonzero_is_preserved.text.includes('self.assertEqual(events, [("chmod", 0o444, False)])'));
  check("case18:interrupts_propagate",newMap.test_18_process_nonzero_is_preserved.text.includes('with self.assertRaises(type(error)):'));
  check("case12:whole_original_regression",newMap.test_12_one_selective_tar_stream.text===oldMap.test_12_one_selective_tar_stream.text);
  check("case22:whole_original_axiom_rejections",newMap.test_22_axiom_rejections.text===oldMap.test_22_axiom_rejections.text);
  check("case34:empty_original_duplicate_is_constructed",newMap.test_34_only_selected_official_originals_preserve_complete_metadata.text.includes('extend([duplicate, copy.deepcopy(duplicate)])'));
  for(const marker of ["BEGIN","PART","END"])
    check("case35:current_marker:"+marker,newMap.test_35_retained_text_roundtrip_caps_and_rejections.text.includes("P196_ACTUAL_PREFIX_FORWARD_OFFICIAL_RETAINED_"+marker+"_BASE64=")&&controller.text.includes("P196_ACTUAL_PREFIX_FORWARD_OFFICIAL_RETAINED_"+marker+"_BASE64="));
  check("case35:current_schema",newMap.test_35_retained_text_roundtrip_caps_and_rejections.text.includes("p196-actual-prefix-forward-official-retained-text-parts-v1"));
  check("fixture:prior_route_removed",!current.text.includes("P196_LATE_PREFIX_TRANSPORT_")&&!current.text.includes("p196-late-prefix-transport")&&!current.text.includes("LatePrefixTransport"));
  check("manifest:exact_scope",JSON.stringify(manifest.scope)===JSON.stringify(scopeContract.scope));
  const expectedScope={subjects:1,original_dependencies:23,accepted191_dependencies:23,other_original_dependencies:0,total_modules:24,
    new_source_axiom_commands:3,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,
    diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false};
  check("manifest:1_23_0_24_3",JSON.stringify(manifest.scope)===JSON.stringify(expectedScope));
  check("manifest:one_unchanged_Forward",manifest.subjects.length===1&&manifest.subjects[0].module==="P196.W20ScalarT240.ActualPrefixForward"&&
    manifest.subjects[0].source.git_blob==="833866648ac7576893da7d2960736e2f97e4bd41"&&manifest.subjects[0].source_changed===false);
  check("manifest:history_prior",manifest.subjects[0].prior_status==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&manifest.subjects[0].current_verification_status==="NOT_INVOKED");
  check("manifest:23_foundations_zero_other",manifest.foundation_bundle.selected.length===23&&manifest.original_objects.length===0);
  check("manifest:empty_official_selection",manifest.selected_official_modules.length===0);
  check("manifest:history_whole_contract",JSON.stringify(manifest.prior_forward_diagnostic)===JSON.stringify(scopeContract.prior_forward_diagnostic));
  check("manifest:three_historical_axioms",manifest.prior_forward_diagnostic.axioms.length===3&&
    JSON.stringify(manifest.subjects[0].axiom_commands)===JSON.stringify(manifest.prior_forward_diagnostic.axioms.map(x=>x.declaration)));
  const parsedTop=[...controller.text.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[1],start:m.index}));
  const controllerFooter=controller.text.indexOf('if __name__ == "__main__":');
  const suppliers=parsedTop.map((r,i)=>({...r,end:i+1<parsedTop.length?parsedTop[i+1].start:controllerFooter,
    text:controller.text.slice(r.start,i+1<parsedTop.length?parsedTop[i+1].start:controllerFooter)}));
  check("controller:33_full_functions",suppliers.length===33);
  const referenced=[...new Set([...current.text.matchAll(/\bC\.([A-Za-z_]\w*)/g)].map(x=>x[1]))].sort();
  function declaration(row,owner,sourcePin,wholeText) {
    const split=row.text.indexOf(":\n");
    check("api:signature_separator:"+owner+"."+row.name,split>=0);
    const type=row.text.slice(0,split), separator=":\n", body=row.text.slice(split+2);
    const record={qualified_name:owner+"."+row.name,source:sourcePin,
      span:{start_byte:utf8(wholeText.slice(0,row.start)).length,end_byte:utf8(wholeText.slice(0,row.end)).length},
      full:row.text,type,separator,body,full_pin:pin(row.text),type_pin:pin(type),body_pin:pin(body)};
    check("api:complete_reconstruction:"+record.qualified_name,type+separator+body===record.full);
    check("api:source_slice:"+record.qualified_name,wholeText.slice(row.start,row.end)===record.full);
    return record;
  }
  const own=newUnits.map(r=>declaration(r,r.name==="main"?"fixtures":"ControllerTests",current.pin,current.text));
  const called=suppliers.map(r=>({...declaration(r,"controller",controller.pin,controller.text),
    directly_referenced:referenced.includes(r.name)}));
  const api={schema:"p196-forward-official-fixed35-complete-api-v1",status:"SOURCE_ONLY_NOT_INVOKED",
    fixture:current.pin,controller:controller.pin,own,retained_controller_functions:called,
    controller_header:{source:controller.pin,start_byte:0,end_byte:utf8(controller.text.slice(0,suppliers[0].start)).length,
      full:controller.text.slice(0,suppliers[0].start),pin:pin(controller.text.slice(0,suppliers[0].start))},
    controller_footer:{source:controller.pin,start_byte:utf8(controller.text.slice(0,controllerFooter)).length,
      end_byte:utf8(controller.text).length,full:controller.text.slice(controllerFooter),pin:pin(controller.text.slice(controllerFooter))},
    fixture_header:{full:current.text.slice(0,newUnits[0].start),pin:pin(current.text.slice(0,newUnits[0].start))},
    fixture_footer:{full:current.text.slice(newMap.main.end),pin:pin(current.text.slice(newMap.main.end))},
    direct_attribute_references:referenced,
    qualification:{python_ast_invocations:0,fixture_invocations:0,controller_invocations:0,native_invocations:0,
      original_payload_reads:0,original_endpoint_requests:0,host_probes:0}};
  return {checks,api,summary:{pass:true,checks:checks.length,own_functions:own.length,
    controller_functions:called.length,directly_referenced_controller_functions:called.filter(x=>x.directly_referenced).length,
    unchanged_complete_functions:unchanged,whole_method_edits:operations.length,
    cases:35,old_forward_negatives:32,new_history_negatives:28,actual_audit_block_paths:9,
    source_only:true,fixture_invocations:0,python_ast_invocations:0,native_invocations:0}};
}
