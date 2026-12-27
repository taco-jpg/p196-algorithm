function bindElaborationRepairPrograms(input,donor,H) {
 const s=JSON.parse(JSON.stringify(input)),f=s.files,o=s.objects,c=s.config,old=JSON.parse(donor["metadata/current_construction_config.json"].raw);
 const J=p=>JSON.parse(donor[p].raw),clone=x=>JSON.parse(JSON.stringify(x));
 const put=(p,r)=>{f[p]={raw:r,pin:H.pinText(r)};return f[p].pin;},json=(p,v)=>{o[p]=v;return put(p,JSON.stringify(v,null,2)+"\n");};
 const pin=p=>f[p].pin,sha=p=>pin(p).sha256,desc=p=>({path:p,...pin(p)});
 const transform=v=>{if(typeof v==="string"){for(const[a,b]of s.metadata_mapping)if(a!==b)v=v.split(a).join(b);return v;}if(Array.isArray(v))return v.map(transform);if(v&&typeof v==="object"){const z=Object.fromEntries(Object.entries(v).map(([k,w])=>[k,transform(w)]));if(v.sha256===old.source.sha256&&"bytes"in z)z.bytes=c.source.bytes;if(v.sha256===old.source_API.record.sha256&&"bytes"in z)z.bytes=c.source_API.bytes;if(v.sha256===old.Root_source_API.record.sha256&&"bytes"in z)z.bytes=c.Root_source_API.bytes;if(v.source_bytes===old.source.bytes)z.source_bytes=c.source.bytes;return z;}return v;};
 const derivations=[];
 function derive(path,special=[]) {
   let r=donor[path].raw,ops=[];
   function replace(from,to,label,expected) {
     if(from===to)return;
     const positions=[];let at=0;while((at=r.indexOf(from,at))!==-1){positions.push(at);at+=from.length;}
     if(expected!==undefined&&positions.length!==expected)throw Error(path+": "+label+" count "+positions.length+" != "+expected);
     if(!positions.length)return;
     const before=H.pinText(r);r=r.split(from).join(to);
     ops.push({label,from,to,count:positions.length,positions,before,after:H.pinText(r)});
   }
   for(const [a,b] of s.metadata_mapping)replace(a,b,"current source/scope literal");
   const numericMatches=[...r.matchAll(/\b9311\b/g)].map(x=>x.index);
   if(numericMatches.length)replace("9311",String(c.source.bytes),"exact target source byte count",numericMatches.length);
   for(const x of special)replace(x.from,x.to,x.label,x.count);
   put(path,r);derivations.push({path,donor:{commit:c.donor.commit,path:c.donor.prefix+"/"+path,...donor[path].pin},result:pin(path),operations:ops,subject_evaluation:false});
 }
 derive("compile_source/harness/compile_new_module.py",[
   {from:donor["accepted_imports.json"].pin.sha256,to:sha("accepted_imports.json"),label:"operative 28-path accepted import receipt",count:1},
   {from:donor["compile_source/harness/execution_inputs.json"].pin.sha256,to:sha("compile_source/harness/execution_inputs.json"),label:"operative 38-path execution inputs",count:1}
 ]);
 derive("restore_inputs.py",[
   {from:donor["requirements.json"].pin.sha256,to:sha("requirements.json"),label:"exact current requirements hash",count:2},
   {from:donor["checkout_payload_index.json"].pin.sha256,to:sha("checkout_payload_index.json"),label:"exact current checkout index hash",count:1},
   {from:"CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,to:"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,label:"exact current checkout index bytes",count:1},
   {from:old.checkout.tree,to:c.checkout.tree,label:"current checkout tree",count:1},
   {from:"index['total_payload_bytes'] == "+old.checkout.bytes,to:"index['total_payload_bytes'] == "+c.checkout.bytes,label:"current checkout sum",count:1}
 ]);
 const oldRootBlock="         root_review['independent_review_commit'] == plan['source_api_review_commit'] and\n         root_review['independent_review']['sha256'] == plan['source_api_review_sha256'] and\n         root_review['independent_review']['git_blob'] == source_review_identity['git_blob'] and\n         root_review['independent_review']['bytes'] == source_review_identity['bytes'] and";
 const newRootBlock="         root_review['Root_adoption']['independent_review']['commit'] == plan['source_api_review_commit'] and\n         root_review['Root_adoption']['independent_record']['sha256'] == plan['source_api_review_sha256'] and\n         root_review['Root_adoption']['independent_record']['git_blob'] == source_review_identity['git_blob'] and\n         root_review['Root_adoption']['independent_record']['bytes'] == source_review_identity['bytes'] and";
 derive("require_actual_dependencies.py",[
   {from:oldRootBlock,to:newRootBlock,label:"current Root nested peer provenance",count:1},
   {from:"         root_review['source_status'] == '"+c.source_status+"' and root_review['actual']['object'] is None and",
    to:"         root_review['proof_status'] == 'SOURCE_ONLY_UNCOMPILED' and\n         root_review['source_status'] == '"+c.source_status+"' and root_review['compiled'] is False and\n         root_review['actual_current'] is None and root_review['actual_object'] is None and",
    label:"current Root explicit uncompiled fields",count:1}
 ]);
 derive("official/replay_owned_module.py");
 derive("official/run_same_object.py");
 derive("print_retained_diagnostics.py");
 derive("owned_decoder/decode_owned_original.js");
 derive("workflow.yml.draft",[
   {from:"restoration repair 1 and same-object verification",to:"elaboration repair 1 and same-object verification",label:"current workflow title",count:1},
   {from:"research-41ada-rolling-pair-residue-memory32-0001-restoration-repair1",to:"research-41ada-rolling-pair-residue-memory32-0001-elaboration-repair1-compile",label:"distinct workflow concurrency",count:1},
   {from:"p196-rolling-pair-residue-memory32-0001-restoration-repair1-first-compile-",to:"p196-rolling-pair-residue-memory32-0001-elaboration-repair1-compile-",label:"distinct artifact name",count:1}
 ]);
 const contract=transform(J("compile_source/first_compile_contract.json"));
 Object.assign(contract,{harness_sha256:sha("compile_source/harness/compile_new_module.py"),execution_inputs_sha256:sha("compile_source/harness/execution_inputs.json"),inventory_sha256:sha("compile_source/harness/import_inventory.json"),endpoint_plan_sha256:sha("compile_source/harness/endpoint_plan.json"),requirements_sha256:sha("requirements.json"),accepted_import_receipt_sha256:sha("accepted_imports.json")});
 json("compile_source/first_compile_contract.json",contract);
 derive("install_new_source.py",[{from:donor["compile_source/first_compile_contract.json"].pin.sha256,to:sha("compile_source/first_compile_contract.json"),label:"current complete compile contract",count:1}]);
 const lineage={...c.donor,accepted_checks_replayed:0};
 const role=transform(J("owned_decoder/role_projection.json"));Object.assign(role,{producer:desc("print_retained_diagnostics.py"),decoder:desc("owned_decoder/decode_owned_original.js")});json("owned_decoder/role_projection.json",role);
 const dec=transform(J("owned_decoder/binding_contract.json"));
 for(const k of ["reviewed_immediate_template","prior_actual_scope","prior_actual_scopes","preflight_repair","restoration_repair"])delete dec[k];
 Object.assign(dec,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),accepted_donor:{commit:c.donor.commit,source:donor["owned_decoder/decode_owned_original.js"].pin,source_operations_acceptance:c.donor.accepted_operations,accepted_checks_replayed:0},current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:sha("require_actual_dependencies.py"),current_scope:c.current_scope,prior_closed_scopes:c.prior_closed_scopes,prior_scope_not_reopened:true});
 dec.scope.source=c.source;json("owned_decoder/binding_contract.json",dec);
 const stdout=transform(J("stdout_export_contract.json"));stdout.producer=desc("print_retained_diagnostics.py");stdout.source={module:c.module,...c.source};json("stdout_export_contract.json",stdout);
 const intake=transform(J("original_intake_contract.json"));
 for(const k of ["prior_actual_scope","prior_actual_scopes","preflight_repair","restoration_repair","current_operations_parent"])delete intake[k];
 Object.assign(intake,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),source:c.source,source_commit:c.source_commit,fixed_role_projection:desc("owned_decoder/role_projection.json"),current_scope:c.current_scope,prior_closed_scopes:c.prior_closed_scopes,current_operations_donor:c.donor.commit,prior_scopes_permanently_closed:true});json("original_intake_contract.json",intake);
 const budget=transform(J("metadata/first_attempt_budget.json"));budget.rationale="The exact current 9337-byte repaired structural source imports the genuine Generic16 FULL object. One new target compilation, one same-object kernel replay and one fresh seven-endpoint audit have separate 60-second limits. The prior 9311-byte compiler error remains closed; no imported proof replay is authorized.";budget.current_scope=c.current_scope;budget.prior_target_compile_calls=1;json("metadata/first_attempt_budget.json",budget);
 const plan=transform(J("plan.json"));
 for(const k of ["preflight_repair","restoration_repair","historical_source_API_pending_import_count"])delete plan[k];
 Object.assign(plan,{compile_preparation_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:7,parent_source_inventory_sha256:sha("history/parent_source_inventory.json"),source_API_roles_alias_one_exact_Root_record:false,source_api_review_commit:c.source_API_commit,source_api_review_sha256:c.source_API.sha256,source_preparation_review_sha256:c.source_API.sha256,source_Root_API_adoption_sha256:c.Root_source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_api_review_sha256:c.Root_source_API.sha256,donor_operations:lineage,reviewed_immediate_template:lineage,current_scope:c.current_scope,prior_current_workflow_attempts:3,prior_current_target_compile_calls:1,prior_current_official_helper_calls:0,old_target_attempts:1,current_source_attempts:0,source_proof_status:c.source_status,prospective_current_source_API_required_status:c.source_API_status,checkout_payload_count:c.checkout.count,checkout_payload_bytes:c.checkout.bytes,checkout_maximum_payload_bytes:c.checkout.maximum,checkout_payload_tree:c.checkout.tree});
 const paths={restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const[k,p]of Object.entries(paths))plan[k]=sha(p);
 plan.compile_source_files=plan.compile_source_files.map(row=>({path:row.path,...pin("compile_source/"+row.path)}));
 plan.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:c.protocol,source:"print_retained_diagnostics.py",sha256:sha("print_retained_diagnostics.py")};
 json("plan.json",plan);
 derive("run_first_compile.py",[{from:donor["plan.json"].pin.sha256,to:sha("plan.json"),label:"exact current plan digest",count:1}]);
 s.program_derivations=derivations;s.digest_paths=paths;s.lineage=lineage;s.subject_program_evaluations=0;
 return s;
}
return bindElaborationRepairPrograms;
