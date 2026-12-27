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
  S.pending_harness_pin=derive("templates/compile_new_module.py","compile_source/harness/compile_new_module.py",[
    [D.mapping["accepted_imports.json"].sha256,"__MIXED_ACCEPTED_IMPORTS_SHA256__",1],
    [D.mapping["compile_source/harness/execution_inputs.json"].sha256,"__MIXED_EXECUTION_INPUTS_SHA256__",1],
    ["FROZEN_40_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS","FROZEN_42_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",1],
    ['data["accepted_dependency_modules"]!=40','data["accepted_dependency_modules"]!=42',1],
    ['data["required_dependency_modules"]!=40','data["required_dependency_modules"]!=42',1],
    ['data["target_closure_modules"]!=41','data["target_closure_modules"]!=43',1],
    ['len(rows)!=80','len(rows)!=84',1],
    ['len({row["path"] for row in rows})!=80','len({row["path"] for row in rows})!=84',1],
    ['extra["dependency_count"]!=40','extra["dependency_count"]!=42',1],
    ['extra["complete_closure_count"]!=41','extra["complete_closure_count"]!=43',1],
    ['len(rows)!=123',"len(rows)!=int('__MIXED_PROTECTED_PATHS__')",1],
    ['len({row["path"] for row in rows})!=123',"len({row[\"path\"] for row in rows})!=int('__MIXED_PROTECTED_PATHS__')",1]
  ]);
  S.pending_installer_pin=derive("templates/install_new_source.py","install_new_source.py",[
    [D.mapping["compile_source/first_compile_contract.json"].sha256,"__MIXED_COMPILE_CONTRACT_SHA256__",1],
    ["af257013317a063b5baa009f350709bf979754bd",S.constants.source_commit,1],
    ["PASS_NATIVE_SEEDED_LEARNER_TRACE_SOURCE_API",S.source_request.required_status,1],
    ["4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00",S.source_pin.sha256,1],
    ["int('123')","int('__MIXED_PROTECTED_PATHS__')",1]
  ]);
  S.pending_wrapper_pin=derive("templates/run_same_object.py","official/run_same_object.py",[
    ["audit two endpoints","audit three endpoints",1],
    ["SOURCE_BYTES = 7569","SOURCE_BYTES = 9239",1],
    ["4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00",S.source_pin.sha256,1],
    ["endpoint['endpoint_count'] == 2","endpoint['endpoint_count'] == 3",1],
    ["Exactly the accepted two endpoint statements","Exactly the accepted three endpoint statements",1],
    ["inventory['accepted_dependency_modules'] == 40","inventory['accepted_dependency_modules'] == 42",1],
    ["inventory['required_dependency_modules'] == 40","inventory['required_dependency_modules'] == 42",1],
    ["inventory['prospective_total_module_closure'] == 41","inventory['prospective_total_module_closure'] == 43",1],
    ["len(inventory['modules']) == 40","len(inventory['modules']) == 42",1],
    ["Exactly the accepted 40 imports and additive 41-module closure","Exactly the accepted 42 imports and additive 43-module closure",1],
    ["len(imported) == 40","len(imported) == 42",1],
    ["len(inputs['protected_files']) == 123","len(inputs['protected_files']) == int('__MIXED_PROTECTED_PATHS__')",1],
    ["len(original) == 124","len(original) == int('__MIXED_COMPILE_PROTECTIONS__')",1],
    ["All 123 original inputs plus the untouched target source","All exact original inputs plus the untouched target source",1],
    ["len(closure) == 41","len(closure) == 43",1],
    ["review['endpoint_count'] == 2","review['endpoint_count'] == 3",1],
    ["plan['accepted_dependencies'] == 40","plan['accepted_dependencies'] == 42",1],
    ["plan['target_closure'] == 41","plan['target_closure'] == 43",1],
    ["len(before) == 146","len(before) == int('__MIXED_OFFICIAL_PROTECTIONS__')",1],
    ["plan['prospective_official_protection_entries'] == 146","plan['prospective_official_protection_entries'] == int('__MIXED_OFFICIAL_PROTECTIONS__')",1],
    ["Exact 123 prior and 23 current original/source verification protections","Exact reviewed prior and 23 current original/source verification protections",1],
    ["'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 3",1]
  ]);
  return S.recovery_new_materialization_records;
}