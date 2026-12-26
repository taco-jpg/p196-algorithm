function buildLookupPrograms(O,L,H){
  const cp=x=>JSON.parse(JSON.stringify(x)),dump=x=>JSON.stringify(x,null,2)+"\n";
  const put=(p,s)=>{O.files[p]=typeof s==="string"?s:dump(s);return H.describe(O.files[p]);};
  if(O.sourceApiReviewPending||!O.sourceApiReview)throw Error("Root source/API gate remains pending");
  const derive=(path,more=[])=>{
    let s=O.raw[path],edits=[];
    for(const e of [...O.commonEdits,...(O.specificEdits[path]??[]),...more]){
      const count=s.split(e.from).length-1;
      if(e.count===undefined&&count===0)continue;
      if(count!==(e.count??count)||count===0)throw Error("Exact source edit count "+path+" "+e.from.slice(0,80));
      s=s.split(e.from).join(e.to);edits.push({from:e.from,to:e.to,count});
    }
    let inverse=s;
    for(const e of [...edits].reverse()){
      if(inverse.split(e.to).length-1!==e.count)throw Error("Inverse edit count "+path+" "+e.to.slice(0,80));
      inverse=inverse.split(e.to).join(e.from);
    }
    if(inverse!==O.raw[path])throw Error("Inverse byte mismatch "+path);
    O.derivations[path]={schema:"p196-exact-source-derivation-v1",path,parent_commit:O.recipeCommit,parent_path:O.recipePrefix+"/"+path,parent:H.describe(O.raw[path]),derived:H.describe(s),edits,operations:edits.length,substitutions:edits.reduce((n,e)=>n+e.count,0),exact_forward:true,exact_inverse:true,subject_calls:0};
    put(path,s);return H.describe(s);
  };
  O.harnessPin=derive("compile_source/harness/compile_new_module.py",[
    {from:O.recipePlan.accepted_import_receipt_sha256,to:O.importReceiptPin.sha256,count:1},
    {from:O.recipePlan.execution_inputs_sha256,to:O.inputsPin.sha256,count:1},
    {from:"edge execution input pin",to:"lookup execution input pin",count:1},
    {from:"edge import scope",to:"lookup import scope",count:1},
    {from:"reviewed edge source changed",to:"reviewed lookup source changed",count:1},
    {from:"edge protection count",to:"lookup protection count",count:1},
    {from:"edge required input changed:",to:"lookup required input changed:",count:1}
  ]);
  O.restorerPin=derive("restore_inputs.py",[
    {from:"\nREQUIREMENTS_SHA = '"+O.recipePlan.requirements_sha256+"'",to:"\nREQUIREMENTS_SHA = '"+O.requirementsPin.sha256+"'",count:1},
    {from:"\nORIGINAL_REQUIREMENTS_SHA = '"+O.recipePlan.requirements_sha256+"'",to:"\nORIGINAL_REQUIREMENTS_SHA = '"+O.requirementsPin.sha256+"'",count:1},
    {from:"\nCHECKOUT_INDEX_SHA = '"+O.recipePlan.checkout_payload_index_sha256+"'",to:"\nCHECKOUT_INDEX_SHA = '"+O.checkoutPin.sha256+"'",count:1},
    {from:"\nCHECKOUT_INDEX_BYTES = 8680",to:"\nCHECKOUT_INDEX_BYTES = "+O.checkoutPin.bytes,count:1},
    {from:"\nCHECKOUT_TREE = '"+O.recipePlan.checkout_payload_tree+"'",to:"\nCHECKOUT_TREE = '"+O.checkoutIndex.git_tree+"'",count:1},
    {from:"== 45",to:"== 44",count:2},
    {from:"== 6326765",to:"== "+O.checkoutIndex.total_payload_bytes,count:1}
  ]);
  O.guardPin=derive("require_actual_dependencies.py");
  O.workflowPin=derive("workflow.yml.draft");
  O.producerPin=derive("print_retained_diagnostics.py");
  const cc=cp(JSON.parse(O.raw["compile_source/first_compile_contract.json"]));
  Object.assign(cc,{schema:"p196-native-lookup-clause-capture-new-compile-contract-v1",status:"FROZEN_REVIEWED_LOOKUP_SOURCE_PREFIX_FULL_GATE_REQUIRED",source_boundary_commit:L.commit,module:L.module,source_sha256:L.sourcePin.sha256,source_bytes:L.sourcePin.bytes,source_review_sha256:O.sourceApiReview.sha256,source_review_status:L.requiredReviewFields.status,harness_sha256:O.harnessPin.sha256,execution_inputs_sha256:O.inputsPin.sha256,inventory_sha256:O.inventoryPin.sha256,endpoint_plan_sha256:O.endpointPlanPin.sha256,requirements_sha256:O.requirementsPin.sha256,accepted_import_receipt_sha256:O.importReceiptPin.sha256,endpoint_count:3,endpoints:L.endpoints});
  O.compileContract=cc;O.compileContractPin=put("compile_source/first_compile_contract.json",cc);
  O.installerPin=derive("install_new_source.py",[
    {from:O.recipePlan.compile_contract_sha256,to:O.compileContractPin.sha256,count:1},
    {from:"FROZEN_REVIEWED_EDGE_SOURCE_PREFIX_FULL_GATE_REQUIRED",to:"FROZEN_REVIEWED_LOOKUP_SOURCE_PREFIX_FULL_GATE_REQUIRED",count:1},
    {from:O.recipePlan.compile_preparation_commit,to:L.commit,count:1},
    {from:O.recipePlan.source_sha256,to:L.sourcePin.sha256,count:1}
  ]);
  let planText=JSON.stringify(O.recipePlan);
  for(const e of O.commonEdits)planText=planText.split(e.from).join(e.to);
  O.plan=JSON.parse(planText);
  Object.assign(O.plan,{status:"BOUND_FULL_IMPORTS_AND_ROOT_SOURCE_API_FIRST_COMPILE_PENDING_ACTIVATION",compile_preparation_commit:L.commit,parent_source_inventory_sha256:O.sourceParentInventoryPin.sha256,parent_source_files:31,source_sha256:L.sourcePin.sha256,source_bytes:L.sourcePin.bytes,source_api_review_sha256:O.sourceApiReview.sha256,source_preparation_review_sha256:O.sourceApiReview.sha256,root_source_api_adoption_sha256:O.sourceApiReview.sha256,source_api_review_pending:false,endpoint_count:3,endpoints:L.endpoints,distinct_payloads:74,operations_parent_commit:O.recipeCommit,operations_parent_review_sha256:O.recipePeer.sha256,accepted_import_source_inventory_sha256:L.inventoryPin.sha256,checkout_payload_tree:O.checkoutIndex.git_tree,checkout_payload_count:44,checkout_payload_bytes:O.checkoutIndex.total_payload_bytes,checkout_maximum_payload_bytes:O.checkoutIndex.maximum_payload_bytes});
  const pinMap={workflow_sha256:O.workflowPin,harness_sha256:O.harnessPin,execution_inputs_sha256:O.inputsPin,inventory_sha256:O.inventoryPin,endpoint_plan_sha256:O.endpointPlanPin,compile_contract_sha256:O.compileContractPin,dependency_guard_sha256:O.guardPin,dependency_binding_sha256:O.bindingPin,acceptance_contracts_sha256:O.contractsPin,accepted_import_receipt_sha256:O.importReceiptPin,requirements_sha256:O.requirementsPin,restorer_sha256:O.restorerPin,installer_sha256:O.installerPin,checkout_payload_index_sha256:O.checkoutPin,checkout_transport_contract_sha256:O.transportPin,prefix_full_gate_sha256:O.gatePin};
  for(const [k,pin]of Object.entries(pinMap))O.plan[k]=pin.sha256;
  O.plan.compile_source_files=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json","NativeLookupClauseCapture.lean.txt"].map(p=>({path:p,sha256:H.describe(O.files["compile_source/"+p]).sha256,bytes:H.describe(O.files["compile_source/"+p]).bytes}));
  O.plan.stdout_diagnostic.sha256=O.producerPin.sha256;
  O.planPin=put("plan.json",O.plan);
  O.coordinatorPin=derive("run_first_compile.py",[{from:"PLAN_SHA = '"+H.describe(O.raw["plan.json"]).sha256+"'",to:"PLAN_SHA = '"+O.planPin.sha256+"'",count:1}]);
  for(const[p,d]of Object.entries(O.derivations))put("derivations/"+p+".json",d);
  return {operations:Object.values(O.derivations).reduce((n,d)=>n+d.operations,0),substitutions:Object.values(O.derivations).reduce((n,d)=>n+d.substitutions,0),plan:O.planPin,coordinator:O.coordinatorPin};
}
