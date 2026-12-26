function buildLookupMetadata(O,L,H,gitTree,reviewText,reviewCommit){
  const cp=x=>JSON.parse(JSON.stringify(x));
  const dump=x=>JSON.stringify(x,null,2)+"\n";
  const put=(path,value)=>{O.files[path]=typeof value==="string"?value:dump(value);return H.describe(O.files[path]);};
  if(typeof reviewText!=="string"||!reviewText.length)throw Error("Genuine Root source/API review remains unbound");
  const review=JSON.parse(reviewText),reviewPin=H.describe(reviewText);
  const required=cp(L.requiredReviewFields);required.reviewed_commit=L.commit;
  for(const [k,v]of Object.entries(required)){if(JSON.stringify(review[k])!==JSON.stringify(v))throw Error("Root source/API selector "+k);}
  if(!/^[0-9a-f]{40}$/.test(reviewCommit))throw Error("Immutable actual review commit required");
  O.sourceApiReview={commit:reviewCommit,...reviewPin};
  O.sourceApiReviewPending=false;
  put("compile_source/independent_source_API_review.json",reviewText);
  put("reference/root_source_api_adoption.json",reviewText);
  const rd={path:"compile_source/independent_source_API_review.json",sha256:reviewPin.sha256,bytes:reviewPin.bytes};
  O.sourceApiGate={schema:"p196-native-lookup-clause-capture-source-api-gate-v1",status:"BOUND_GENUINE_ROOT_SOURCE_API_REVIEW",source_commit:L.commit,source:L.sourcePin,required_status:required.status,required_fields:required,review:O.sourceApiReview,source_api_review_pending:false,execution_authorized:false};
  put("source_api_gate.json",O.sourceApiGate);
  O.inventory.status="EXACT_31_ACCEPTED_IMPORTS_ROOT_SOURCE_API_BOUND";
  O.inventoryPin=put("compile_source/harness/import_inventory.json",O.inventory);
  O.endpointPlan.source_api_review_sha256=reviewPin.sha256;
  O.endpointPlan.source_api_review_pending=false;
  O.endpointPlanPin=put("compile_source/harness/endpoint_plan.json",O.endpointPlan);
  O.contracts=cp(JSON.parse(O.raw["acceptance_contracts.json"]));
  O.contracts.schema="p196-native-lookup-clause-capture-acceptance-contracts-v1";
  O.contracts.source_api={required_status:required.status,required_fields:required,required_subject_commit:L.commit,actual_review:rd};
  O.contracts.source_inventory={path:"reference/accepted_source_inventory.json",sha256:L.inventoryPin.sha256,bytes:L.inventoryPin.bytes};
  O.contracts.root_source_adoption={path:"reference/root_source_api_adoption.json",sha256:reviewPin.sha256,bytes:reviewPin.bytes};
  O.contracts.root_source_evidence_alias_same_as_independent_review=true;
  O.contractsPin=put("acceptance_contracts.json",O.contracts);
  O.binding=cp(JSON.parse(O.raw["dependency_binding.json"]));
  Object.assign(O.binding,{schema:"p196-native-lookup-clause-capture-accepted-import-binding-v1",source_commit:L.commit,module:L.module,source_sha256:L.sourcePin.sha256,source_bytes:L.sourcePin.bytes,source_api_review:rd,source_api_review_pending:false,accepted_dependencies:31,required_dependencies:31,pending_full_dependencies:0,target_closure:32,protected_paths:75,distinct_payloads:74,original_source_inventory_sha256:L.inventoryPin.sha256,runtime_inventory_sha256:O.inventoryPin.sha256,accepted_import_receipt_sha256:O.importReceiptPin.sha256,prefix_import_record:cp(L.inventory.modules.find(x=>x.module.endsWith(".PrefixAcceptanceContinuation")))});
  O.bindingPin=put("dependency_binding.json",O.binding);
  const evidenceMap={
    "accepted_imports.json":"accepted_imports.json",
    "accepted_dependencies/accepted_source_inventory.json":"reference/accepted_source_inventory.json",
    "accepted_dependencies/native_cnf_verification.json":"reference/native_cnf_verification.json",
    "accepted_dependencies/native_cnf_canonical_summary.json":"reference/native_cnf_canonical_summary.json",
    "source_api_review.json":"compile_source/independent_source_API_review.json",
    "accepted_dependencies/root_source_api_adoption.json":"reference/root_source_api_adoption.json",
    "accepted_dependencies/prefix_strict_compile_receipt.json":"reference/prefix_strict/compile_receipt.json",
    "accepted_dependencies/prefix_strict_compiled_only_report.json":"reference/prefix_strict/compiled_only_report.json",
    "accepted_dependencies/prefix_strict_peer.json":"reference/prefix_strict/independent_strict_review.json",
    "accepted_dependencies/prefix_strict_root.json":"reference/prefix_strict/root_strict_adoption.json",
    "accepted_dependencies/prefix_full_gate.json":"prefix_full_gate.json"
  };
  const q=cp(JSON.parse(O.raw["requirements.json"]));
  const oldD="/workspace/scratch/41adaf5a294f/native_edge_acceptance_continuation/first_compile";
  const newD=O.newRuntimeRoot,contents={},destinations=[];
  for(const row of q.destinations){
    if(row.path.startsWith(oldD+"/")){
      const rel=row.path.slice(oldD.length+1),file=evidenceMap[rel];
      if(!file)throw Error("Unmapped target evidence "+rel);
      const body=O.files[file]??O.raw[file];if(typeof body!=="string")throw Error("Missing exact evidence body "+file);
      const d=H.describe(body),path=newD+"/"+rel;
      destinations.push({path,sha256:d.sha256,bytes:d.bytes,content_key:d.sha256});
      if(!contents[d.sha256])contents[d.sha256]={destination:path.slice("/workspace/scratch/41adaf5a294f/".length),bytes:d.bytes,sha256:d.sha256,kind:"git_blob",blob:d.git_blob,repository:"taco-jpg/p196-algorithm",origin:"EXACT_OWNED_CHECKOUT_METADATA"};
    }else{
      destinations.push(cp(row));contents[row.content_key]=cp(q.contents[row.content_key]);
    }
  }
  Object.assign(q,{schema:"p196-native-lookup-clause-capture-restoration-requirements-v1",status:"BOUND_EXACT_ACCEPTED_IMPORTS",compile_preparation_commit:L.commit,accepted_dependencies:31,required_dependencies:31,pending_full_dependencies:0,target_closure:32,required_paths:destinations.length,distinct_payloads:Object.keys(contents).length,destinations,contents,required_bytes:destinations.reduce((n,x)=>n+x.bytes,0),unique_bytes:Object.values(contents).reduce((n,x)=>n+x.bytes,0),new_runtime_destination:newD+"/hosted_runtime",source_api_review_pending:false,prefix_full_acceptance_pending:false});
  if(q.required_paths!==75||q.distinct_payloads!==74)throw Error("Exact Lookup input scope");
  O.requirements=q;O.requirementsPin=put("requirements.json",q);
  O.inputs=cp(JSON.parse(O.raw["compile_source/harness/execution_inputs.json"]));
  Object.assign(O.inputs,{schema:"p196-native-lookup-clause-capture-execution-inputs-v1",module:L.module,source_sha256:L.sourcePin.sha256,accepted_dependencies_at_source_freeze:31,pending_full_dependency_modules:0,import_inventory_sha256:O.inventoryPin.sha256,requirements_sha256:O.requirementsPin.sha256,protected_files:destinations.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})),source_api_review_pending:false,prefix_full_acceptance_pending:false});
  O.inputsPin=put("compile_source/harness/execution_inputs.json",O.inputs);
  const entries=Object.values(contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  if(entries.length!==44)throw Error("Exact unique checkout scope");
  const tree=gitTree(entries.map(x=>({path:x.sha256,git_blob:x.git_blob,bytes:x.bytes})),H.sha1Bytes,H.utf8Bytes);
  O.checkoutIndex={schema:"p196-native-lookup-clause-capture-checkout-payload-index-v1",repository:"taco-jpg/p196-algorithm",relative_directory:"checkout_payloads",origin_requirements:O.requirementsPin,git_tree:tree,entry_count:entries.length,total_payload_bytes:entries.reduce((n,x)=>n+x.bytes,0),maximum_payload_bytes:Math.max(...entries.map(x=>x.bytes)),entries,actual_restoration_calls:0,actual_network_payload_reads:0};
  O.checkoutPin=put("checkout_payload_index.json",O.checkoutIndex);
  O.transport=cp(JSON.parse(O.raw["checkout_transport_contract.json"]));
  Object.assign(O.transport,{status:"BOUND_SOURCE_API_AND_PREFIX_FULL_SOURCE_ONLY",scope:"NativeLookupClauseCapture first strict compile using exactly the same 31 FULL-accepted import pairs",accepted_dependencies_at_source_freeze:31,endpoint_count:3,source_sha256:L.sourcePin.sha256,source_bytes:L.sourcePin.bytes,original_requirements:O.requirementsPin,method_parent_commit:O.recipeCommit,method_parent_prefix:O.recipePrefix,method_parent_restorer_sha256:H.describe(O.raw["restore_inputs.py"]).sha256,method_independent_source_review:O.recipePeer});
  O.transport.current_records.distinct_payload_locators=74;
  Object.assign(O.transport.checkout,{git_tree:tree,index:{path:"checkout_payload_index.json",...O.checkoutPin},unique_payloads:44,direct_git_payloads:44,total_bytes:O.checkoutIndex.total_payload_bytes,max_file_bytes:O.checkoutIndex.maximum_payload_bytes});
  O.transportPin=put("checkout_transport_contract.json",O.transport);
  O.evidenceMap=evidenceMap;
  return {source_api_review:O.sourceApiReview,requirements:O.requirementsPin,paths:75,payloads:74,checkout_payloads:44,checkout_tree:tree,imports:31,closure:32,subject_calls:0};
}
