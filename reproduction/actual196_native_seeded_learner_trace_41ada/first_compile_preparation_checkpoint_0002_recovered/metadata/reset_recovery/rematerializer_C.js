function(S,D,H) {
  const expected=JSON.parse(load("mixedRecovery_incident_raw")).unpublished_template_identities_from_prior_tool_results;
  const put=(path,raw)=>{const pin=H.pin(raw);S.bodies[pin.git_blob]=raw;S.mapping[path]={path,mode:"100644",...pin};return S.mapping[path];};
  const derive=(path,donor,pairs)=>{
    const before=D.bodies[D.mapping[donor].git_blob];if(typeof before!=="string")throw Error("Missing exact donor "+donor);
    let text=before;const edits=[];
    for(const [from,to,count]of [...S.naming_pairs,...pairs]){
      if(from===to)continue;const n=text.split(from).length-1;
      if(count!==undefined&&n!==count)throw Error("Rematerialization selector "+path+" / "+from+" / "+n);
      if(!n)continue;const positions=[];let at=0,i;
      while((i=text.indexOf(from,at))>=0){positions.push({before:i,after:i+positions.length*(to.length-from.length)});at=i+from.length;}
      edits.push({from,to,count:n,positions});text=text.split(from).join(to);
    }
    const pin=put(path,text),wanted=expected.find(x=>x.path===path),matched=pin.bytes===wanted.bytes&&pin.sha256===wanted.sha256&&pin.git_blob===wanted.git_blob;
    const result={path,donor:D.mapping[donor],recorded_unpublished_identity:wanted,materialized:pin,exact_pre_reset_identity:matched,
      prior_source_comparisons_replayed:0,comparison_receipt_reconstructed:false,source_program_calls:0,forward_edits:edits,
      inverse_specification:"Apply listed edits in reverse order at recorded after positions; no prior comparison receipt is reconstructed."};
    S.recovery_new_materialization_records.push(result);
    put("metadata/reset_recovery/"+path.replaceAll("/","__")+".json",JSON.stringify(result,null,2)+"\n");
    return pin;
  };

  const rr=D.bodies[D.mapping["restore_inputs.py"].git_blob],tree=rr.match(/^CHECKOUT_TREE = '([0-9a-f]{40})'$/m)[1];
  S.pending_restorer_pin=derive("templates/restore_inputs.py","restore_inputs.py",[
    [D.mapping["requirements.json"].sha256,"__MIXED_REQUIREMENTS_SHA256__",2],
    [D.mapping["checkout_payload_index.json"].sha256,"__MIXED_CHECKOUT_INDEX_SHA256__",1],
    ["CHECKOUT_INDEX_BYTES = "+D.mapping["checkout_payload_index.json"].bytes,"CHECKOUT_INDEX_BYTES = int('__MIXED_CHECKOUT_INDEX_BYTES__')",1],
    [tree,"__MIXED_CHECKOUT_TREE__",1],["== 90","== int('__MIXED_CHECKOUT_COUNT__')",2],
    ["== 11221145","== int('__MIXED_CHECKOUT_BYTES__')",1],
    ["<= 3154488","<= int('__MIXED_CHECKOUT_MAXIMUM_BYTES__')",3],
    ["== 3154488","== int('__MIXED_CHECKOUT_MAXIMUM_BYTES__')",1],
    ["int('123')","int('__MIXED_PROTECTED_PATHS__')",2],
    ["int('120')","int('__MIXED_DISTINCT_PAYLOADS__')",1],
    ["requirements['accepted_dependencies'] == 40","requirements['accepted_dependencies'] == 42",1],
    ["requirements['required_dependencies'] == 40","requirements['required_dependencies'] == 42",1],
    ["requirements['target_closure'] == 41","requirements['target_closure'] == 43",1],
    ["'source_object_import_pairs': 40","'source_object_import_pairs': 42",1]
  ]);
  const cr=D.bodies[D.mapping["run_first_compile.py"].git_blob],plan=cr.match(/^PLAN_SHA = '([0-9a-f]{64})'$/m)[1];
  const oldDirect='["P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement"]';
  const oldEndpoints='["Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace.checked_constructor_labels","Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace.checked_seeded_edge_trace"]';
  S.pending_coordinator_pin=derive("templates/run_first_compile.py","run_first_compile.py",[
    [plan,"__MIXED_CURRENT_PLAN_SHA256__",1],
    ["PROTECTED_COUNT = int('123')","PROTECTED_COUNT = int('__MIXED_PROTECTED_PATHS__')",1],
    ["fresh two-endpoint audit","fresh three-endpoint audit",1],
    ["fresh import audit of the two exact endpoints.","fresh import audit of the three exact endpoints.",1],
    ["inventory['required_dependency_modules'] == 40","inventory['required_dependency_modules'] == 42",1],
    ["inventory['accepted_dependency_modules'] == 40","inventory['accepted_dependency_modules'] == 42",1],
    ["inventory['prospective_total_module_closure'] == 41","inventory['prospective_total_module_closure'] == 43",1],
    ["Actual 40-pair inventory with genuine Constructor and FiniteTrace FULL records","Actual 42-pair inventory with genuine Seeded and SampleUnit FULL records",1],
    [oldDirect,JSON.stringify(S.direct),1],
    ["review['accepted_dependencies'] == 40","review['accepted_dependencies'] == 42",1],
    ["review['endpoint_count'] == 2","review['endpoint_count'] == 3",1],
    ["review['target_closure'] == 41","review['target_closure'] == 43",1],
    ["review['required_dependencies'] == 40","review['required_dependencies'] == 42",1],
    ["constructor_full_acceptance_sha256","seeded_full_acceptance_sha256",2],
    ["finite_trace_full_acceptance_sha256","sample_unit_full_acceptance_sha256",2],
    ["plan['source_sha256'], 7569","plan['source_sha256'], 9239",3],
    ["len(new_closure) == 41","len(new_closure) == 43",1],
    ["'accepted_dependencies': 40","'accepted_dependencies': 42",1],
    ["BOUND_40_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","BOUND_42_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",1],
    ["plan['endpoint_count'] == 2","plan['endpoint_count'] == 3",1],
    [oldEndpoints,JSON.stringify(S.endpoints),1],
    ["plan['accepted_dependencies'] == plan['required_dependencies'] == 40","plan['accepted_dependencies'] == plan['required_dependencies'] == 42",1],
    ["plan['target_closure'] == 41","plan['target_closure'] == 43",1],
    ["0fbc5fef41a8723c25f323d2d4a17281ca6174ff27144bf0f84bf2d8c577c17e",S.api_pin.sha256,1],
    ["4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00",S.source_pin.sha256,1],
    ["plan['source_bytes'] == 7569","plan['source_bytes'] == 9239",1],
    ["official['source_bytes'] == 7569","official['source_bytes'] == 9239",1],
    ["PASS_EXACT_ACCEPTED_CONSTRUCTOR_AND_FINITE_TRACE_FULL_SEEDED_EDGE_IMPORT_BINDING","PASS_EXACT_ACCEPTED_SEEDED_AND_SAMPLE_UNIT_FULL_MIXED_LEARNER_IMPORT_BINDING",1],
    ["dependency_readback['accepted_dependency_modules'] == 40","dependency_readback['accepted_dependency_modules'] == 42",1],
    ["dependency_readback['complete_target_closure'] == 41","dependency_readback['complete_target_closure'] == 43",1],
    ["Installed pairs equal all 40 actual accepted pairs","Installed pairs equal all 42 actual accepted pairs",1],
    ["official['fresh_endpoint_audits'] == 2","official['fresh_endpoint_audits'] == 3",1],
    ["'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 3",1]
  ]);
  return S.recovery_new_materialization_records;
}