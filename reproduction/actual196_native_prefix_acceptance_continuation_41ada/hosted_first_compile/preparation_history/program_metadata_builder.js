function buildPrefixBooleanRepairMetadata(N,X,O,H) {
 const clone=x=>JSON.parse(JSON.stringify(x)),J=x=>JSON.stringify(x,null,2)+"\n";
 const pin=p=>O.rawNew[p]!==undefined?H.describe(O.rawNew[p]):O.aliases[p];
 const put=(p,v)=>{O.rawNew[p]=typeof v==="string"?v:J(v);return pin(p);};
 function derive(path,operations) {
  const parent=N.rawNew[path];if(typeof parent!=="string")throw Error("Missing parent "+path);
  let s=parent;const applied=[];
  for(const op of operations) {
   const count=s.split(op.before).length-1;if(count!==op.count||!op.before)throw Error("Edit count "+path+" "+op.reason+": "+count);
   const offsets=[];let at=0;while((at=s.indexOf(op.before,at))>=0){offsets.push(at);at+=op.before.length;}
   const afterOffsets=offsets.map((v,i)=>v+i*(op.after.length-op.before.length));
   s=s.split(op.before).join(op.after);applied.push({...op,offsets_before:offsets,offsets_after:afterOffsets});
  }
  let b=s;
  for(const op of [...applied].reverse())for(const at of [...op.offsets_after].reverse()){
   if(b.slice(at,at+op.after.length)!==op.after)throw Error("Inverse span "+path+" "+op.reason);
   b=b.slice(0,at)+op.before+b.slice(at+op.after.length);
  }
  if(b!==parent)throw Error("Inverse "+path);
  const d={schema:"p196-exact-prefix-boolean-repair-source-derivation-v1",parent_commit:"b1c539c0d0798c3d7af9b7b4ff8ec8dd5b3bebd8",actual_executed_parent:O.parent,parent_path:O.prefix+"/"+path,parent:H.describe(parent),current:H.describe(s),operation_count:applied.length,replacement_count:applied.reduce((a,x)=>a+x.count,0),operations:applied,exact_inverse:true,subject_calls:0};
  O.derivations[path]=d;put(path,s);put("derivations/"+path+".json",d);return s;
 }
 if(!O.sourcePeer)throw Error("Genuine repair source review required");
 O.sourceApiRequired=clone(X.request.required_review_fields);O.sourceApiRequired.reviewed_commit=O.source_commit;
 for(const[k,v]of Object.entries(O.sourceApiRequired))if(JSON.stringify(O.sourcePeer.value[k])!==JSON.stringify(v))throw Error("Peer field "+k);
 const peer={path:"compile_source/independent_source_API_review.json",sha256:O.sourcePeer.pin.sha256,bytes:O.sourcePeer.pin.bytes};
 put(peer.path,O.sourcePeer.raw);
 O.requirements=clone(N.requirements);
 O.requirements.compile_preparation_commit=O.source_commit;
 O.requirements.status="BOUND_EXACT_ACCEPTED_IMPORTS_AND_ORIGINAL_FAILURE";
 for(const[d,p]of O.evidencePaths){
  const q=pin(p);if(!q)throw Error("Missing evidence "+p);
  const path=O.requirements.workspace_root+"/"+O.runtime+"/"+d;
  const row={path,sha256:q.sha256,bytes:q.bytes,content_key:q.sha256};
  const i=O.requirements.destinations.findIndex(x=>x.path===path);
  if(i<0)O.requirements.destinations.push(row);else O.requirements.destinations[i]=row;
  O.requirements.contents[q.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:q.git_blob,sha256:q.sha256,bytes:q.bytes,owned_preparation_file:p,source_only_marker:false};
 }
 const used=new Set(O.requirements.destinations.map(x=>x.content_key));
 O.requirements.contents=Object.fromEntries(Object.entries(O.requirements.contents).filter(([k])=>used.has(k)));
 Object.assign(O.requirements,{required_paths:71,distinct_payloads:71,required_bytes:O.requirements.destinations.reduce((a,x)=>a+x.bytes,0),unique_bytes:Object.values(O.requirements.contents).reduce((a,x)=>a+x.bytes,0),source_api_review_pending:false,repair_index:1,original_failure_evidence_files:4,original_accepted_source_object_pairs_unchanged:true});
 if(O.requirements.destinations.length!==71||Object.keys(O.requirements.contents).length!==71)throw Error("Requirements count");
 put("requirements.json",O.requirements);
 O.checkoutEntries=Object.values(O.requirements.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 if(O.checkoutEntries.length!==41)throw Error("Checkout count");
 O.checkoutTree=H.treeId(O.checkoutEntries);
 O.checkoutIndex=clone(N.checkoutIndex);
 Object.assign(O.checkoutIndex,{status:"SOURCE_ONLY_GENUINE_REPAIR_SOURCE_API_BOUND",git_tree:O.checkoutTree,origin_requirements:{sha256:pin("requirements.json").sha256,bytes:pin("requirements.json").bytes},entries:O.checkoutEntries,entry_count:41,total_payload_bytes:O.checkoutEntries.reduce((a,x)=>a+x.bytes,0),maximum_payload_bytes:Math.max(...O.checkoutEntries.map(x=>x.bytes)),direct_content_rows:41,direct_content_bytes:O.checkoutEntries.reduce((a,x)=>a+x.bytes,0)});
 put("checkout_payload_index.json",O.checkoutIndex);
 O.inputs=clone(N.inputs);Object.assign(O.inputs,{source_sha256:O.sourcePin.sha256,import_inventory_sha256:pin("compile_source/harness/import_inventory.json").sha256,requirements_sha256:pin("requirements.json").sha256,protected_files:O.requirements.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})),source_api_review_pending:false});
 put("compile_source/harness/execution_inputs.json",O.inputs);
 O.endpointPlan.source_api_review_sha256=O.sourcePeer.pin.sha256;
 put("compile_source/harness/endpoint_plan.json",O.endpointPlan);
 O.acceptanceContracts=clone(N.acceptanceContracts);
 O.acceptanceContracts.source_api={required_status:O.sourcePeer.value.status,required_fields:O.sourceApiRequired,required_subject_commit:O.source_commit,actual_review:peer};
 O.acceptanceContracts.source_inventory={path:"reference/accepted_source_inventory.json",sha256:pin("reference/accepted_source_inventory.json").sha256,bytes:pin("reference/accepted_source_inventory.json").bytes};
 put("acceptance_contracts.json",O.acceptanceContracts);
 O.binding=clone(N.binding);
 Object.assign(O.binding,{source_commit:O.source_commit,source_sha256:O.sourcePin.sha256,source_bytes:O.sourcePin.bytes,source_api_review:peer,source_api_review_pending:false,protected_paths:71,distinct_payloads:71,original_source_inventory_sha256:pin("reference/accepted_source_inventory.json").sha256,runtime_inventory_sha256:pin("compile_source/harness/import_inventory.json").sha256,accepted_import_receipt_sha256:pin("accepted_imports.json").sha256,repair_index:1,original_failure_contract_sha256:pin("original_failure_contract.json").sha256});
 put("dependency_binding.json",O.binding);
 O.checkoutContract=clone(N.checkoutContract);
 Object.assign(O.checkoutContract,{status:"SOURCE_ONLY_GENUINE_REPAIR_SOURCE_API_BOUND",source_bytes:O.sourcePin.bytes,source_sha256:O.sourcePin.sha256,original_reviewed_source_commit:O.source_commit,original_requirements:pin("requirements.json"),next_gate:"Root independent operations review and activation of changed source only; original failure intake remains closed.",source_api_review:{commit:O.sourcePeer.commit,path:O.sourcePeer.path,...O.sourcePeer.pin,status:O.sourcePeer.value.status,exact_raw_readback:true},source_api_review_pending:false,activation_precondition:O.activationHold,repair_index:1,original_failure_contract_sha256:pin("original_failure_contract.json").sha256});
 Object.assign(O.checkoutContract.checkout,{direct_git_payloads:41,git_tree:O.checkoutTree,index:{path:"checkout_payload_index.json",...pin("checkout_payload_index.json")},max_file_bytes:O.checkoutIndex.maximum_payload_bytes,total_bytes:O.checkoutIndex.total_payload_bytes,unique_payloads:41});
 O.checkoutContract.current_records={destinations:71,distinct_payload_locators:71,accepted_source_object_rows:60,tool_rows:2,target_evidence_rows:9};
 O.checkoutContract.original_records={destinations:67,distinct_payload_locators:67,accepted_source_object_rows_unchanged:true,original_target:"PrefixAcceptanceContinuation",target_metadata_is_separate:true,unchanged_original_destination_records:64,updated_target_metadata_records:3,added_original_failure_records:4};
 O.checkoutContract.method_parent_commit="b1c539c0d0798c3d7af9b7b4ff8ec8dd5b3bebd8";
 O.checkoutContract.method_parent_prefix=O.prefix;
 O.checkoutContract.method_parent_restorer_sha256=H.describe(N.rawNew["restore_inputs.py"]).sha256;
 O.checkoutContract.method_independent_source_review={commit:O.parent,path:"reference/accepted_prefix_original_operations_review.json",...H.describe(O.parentOperationsReview.raw)};
 put("checkout_transport_contract.json",O.checkoutContract);
 derive("compile_source/harness/compile_new_module.py",[
  {before:H.describe(N.rawNew["accepted_imports.json"]).sha256,after:pin("accepted_imports.json").sha256,count:1,reason:"Current receipt header retains all sixty accepted pair rows"},
  {before:H.describe(N.rawNew["compile_source/harness/execution_inputs.json"]).sha256,after:pin("compile_source/harness/execution_inputs.json").sha256,count:1,reason:"Current seventy-one protected inputs"},
  {before:"len(rows)!=67",after:"len(rows)!=71",count:1,reason:"Protect four retained original-failure bodies"},
  {before:"for row in rows})!=67",after:"for row in rows})!=71",count:1,reason:"Require seventy-one unique protected paths"}
 ]);
 O.contract=clone(N.contract);
 Object.assign(O.contract,{status:"BOUND_REPAIR_SOURCE_API_FIRST_CHANGED_COMPILE_PENDING_ACTIVATION",source_boundary_commit:O.source_commit,source_sha256:O.sourcePin.sha256,source_bytes:O.sourcePin.bytes,source_review_sha256:O.sourcePeer.pin.sha256,source_review_status:O.sourcePeer.value.status,protected_paths:71,prospective_compile_protection_entries:72,repair_index:1,original_failure_contract_sha256:pin("original_failure_contract.json").sha256});
 const cp={harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",accepted_import_receipt_sha256:"accepted_imports.json"};
 for(const[k,p]of Object.entries(cp))O.contract[k]=pin(p).sha256;
 put("compile_source/first_compile_contract.json",O.contract);
 derive("install_new_source.py",[
  {before:H.describe(N.rawNew["compile_source/first_compile_contract.json"]).sha256,after:pin("compile_source/first_compile_contract.json").sha256,count:1,reason:"Bind exact changed-source compile contract"},
  {before:N.contract.status,after:O.contract.status,count:1,reason:"Only the independently reviewed changed-source continuation"},
  {before:N.source_commit,after:O.source_commit,count:1,reason:"Exact reviewed Boolean-repair source commit"},
  {before:N.contract.source_review_status,after:O.sourcePeer.value.status,count:1,reason:"Repair-specific genuine source/API verdict"},
  {before:"contract['protected_paths']==67",after:"contract['protected_paths']==71",count:1,reason:"Same accepted closure plus four failure bodies"},
  {before:N.sourcePin.sha256,after:O.sourcePin.sha256,count:1,reason:"Exact new source digest"}
 ]);
 derive("restore_inputs.py",[
  {before:H.describe(N.rawNew["requirements.json"]).sha256,after:pin("requirements.json").sha256,count:2,reason:"Both named requirements constants match current exact file"},
  {before:H.describe(N.rawNew["checkout_payload_index.json"]).sha256,after:pin("checkout_payload_index.json").sha256,count:1,reason:"Current immutable checkout index"},
  {before:"CHECKOUT_INDEX_BYTES = "+H.describe(N.rawNew["checkout_payload_index.json"]).bytes,after:"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,count:1,reason:"Current exact index byte count"},
  {before:"CHECKOUT_TREE = '"+N.checkoutIndex.git_tree+"'",after:"CHECKOUT_TREE = '"+O.checkoutTree+"'",count:1,reason:"Current immutable payload tree"},
  {before:"len(index['entries']) == 37",after:"len(index['entries']) == 41",count:1,reason:"All forty-one original payload locators"},
  {before:"index['entry_count'] == 37",after:"index['entry_count'] == 41",count:1,reason:"Exact checkout path cardinality"},
  {before:"== "+N.checkoutIndex.total_payload_bytes+" and",after:"== "+O.checkoutIndex.total_payload_bytes+" and",count:1,reason:"Exact declared checkout byte total"},
  {before:"int('67')",after:"int('71')",count:3,reason:"Seventy-one exact protected paths and payloads"}
 ]);
 O.plan=clone(N.plan);
 Object.assign(O.plan,{status:O.contract.status,parent_source_prefix:O.source_prefix,compile_preparation_commit:O.source_commit,parent_source_files:O.parentPreparationInventory.files.length,source_sha256:O.sourcePin.sha256,source_bytes:O.sourcePin.bytes,source_api_review_pending:false,protected_paths:71,distinct_payloads:71,prospective_compile_protection_entries:72,required_review_status:"PASS_NATIVE_PREFIX_ACCEPTANCE_CONTINUATION_BOOLEAN_REDUCTION_REPAIR_HOSTED_FIRST_COMPILE_PACKET",dispatch_schema:"p196-native-prefix-acceptance-continuation-boolean-repair1-compile-dispatch-v1",repair_index:1,current_source_compile_ordinal:2,prior_changed_source_compiler_calls:1,original_failure_contract_sha256:pin("original_failure_contract.json").sha256,operations_parent_commit:O.parent,operations_parent_review_sha256:H.describe(O.parentOperationsReview.raw).sha256,reviewed_repair_source_unchanged:true,target_source_unchanged:false,checkout_payload_tree:O.checkoutTree,checkout_payload_count:41,checkout_payload_bytes:O.checkoutIndex.total_payload_bytes,checkout_maximum_payload_bytes:O.checkoutIndex.maximum_payload_bytes,activation_precondition:O.activationHold,old_original_intake_closed:true,new_original_intake_calls:0,same_failed_source_retry_authorized:false});
 const paths={requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",accepted_import_receipt_sha256:"accepted_imports.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_preparation_review_sha256:"compile_source/independent_source_API_review.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",workflow_sha256:"workflow.yml.draft",parent_source_inventory_sha256:"history/parent_source_inventory.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",runtime_restorer_sha256:"helpers/restore_runtime_portable.py",artifact_downloader_sha256:"helpers/download_bootstrap_artifacts.py",original_failure_contract_sha256:"original_failure_contract.json"};
 for(const[k,p]of Object.entries(paths))O.plan[k]=pin(p).sha256;
 O.plan.compile_source_files=N.plan.compile_source_files.map(({path})=>({path,sha256:pin("compile_source/"+path).sha256,bytes:pin("compile_source/"+path).bytes}));
 put("plan.json",O.plan);
 const bindingTail="'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256']}";
 derive("run_first_compile.py",[
  {before:H.describe(N.rawNew["plan.json"]).sha256,after:pin("plan.json").sha256,count:1,reason:"Exact current hosted plan"},
  {before:"PROTECTED_COUNT = int('67')",after:"PROTECTED_COUNT = int('71')",count:1,reason:"Current full protected map"},
  {before:bindingTail,after:"'checkout_transport_contract_sha256': plan['checkout_transport_contract_sha256'],\n                'original_failure_contract_sha256': plan['original_failure_contract_sha256']}",count:1,reason:"Exact named dispatch hash for the new failure gate"},
  {before:"len(parent_inventory['files']) == 41",after:"len(parent_inventory['files']) == 59",count:1,reason:"All retained original mathematical source history and exact repair"},
  {before:"All forty-one unchanged reviewed prefix-continuation source-preparation files",after:"All fifty-nine reviewed Boolean-repair source-preparation files and retained history",count:1,reason:"Accurate source-inventory scope"},
  {before:"plan['source_sha256'], 17527",after:"plan['source_sha256'], 17533",count:2,reason:"Both postcompile source identity byte guards"},
  {before:"def execute(package, evidence, state):",after:O.failureGuard.source+"\ndef execute(package, evidence, state):",count:1,reason:"Adopt exact accepted original-failure guard with genuine Prefix schema"},
  {before:"plan['status'] == '"+N.plan.status+"'",after:"plan['status'] == '"+O.plan.status+"'",count:1,reason:"Changed-source continuation only"},
  {before:"    workspace, parent_inventory, provenance = context(package, plan, evidence)",after:"    original_failure = require_original_failure(package, plan)\n    dump(evidence / 'original_failure_readback.json', original_failure)\n    workspace, parent_inventory, provenance = context(package, plan, evidence)",count:1,reason:"Check retained zero-acceptance failure before provider context and restoration"}
 ]);
 for(const[p,d]of Object.entries(O.derivations))put("derivations/"+p+".json",d);
 O.namedPlanFiles=paths;
 O.compiler_status="PASS_NATIVE_PREFIX_ACCEPTANCE_CONTINUATION_BOOLEAN_REDUCTION_REPAIR_FIRST_COMPILE_SOURCE";
 O.source_calls=0;O.status="CONCRETE_REPAIR_SOURCE_PREPARED_PENDING_METADATA_REVIEW";
 return O;
}
