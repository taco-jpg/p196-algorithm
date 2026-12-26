function prepareTransitionCompile(sources,reviewRaw,jointInventoryRaw,baseRaw,proofs,inputMap,parentHarness,H,applyEdits){
  const files={},json=v=>JSON.stringify(v,null,2)+"\n";
  function put(path,raw,git_blob){const p=H(raw);files[path]={raw,...p,...(git_blob?{git_blob}:{})};return p;}
  function need(x,m){if(!x)throw Error(m);}
  const stable=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(q=>[q,v[q]])):v);
  const plan=JSON.parse(sources["endpoint_plan.json"].raw),review=JSON.parse(reviewRaw),primary=JSON.parse(proofs.primary.raw),joint=primary.modules[0],original=JSON.parse(jointInventoryRaw),base=JSON.parse(baseRaw);
  const ROOT=inputMap.ROOT,D=inputMap.D,MODULE=plan.module,sourceCommit=review.reviewed_commit;
  const source=sources["lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileTransitionImage.lean"];
  need(H(source.raw).sha256===plan.source_sha256&&plan.source_bytes===6143,"source");
  need(sourceCommit==="d5501c7cc2354a69cae92eb53c27b541fd35fd47"&&review.status==="PASS_PROFILE_TRANSITION_IMAGE_SOURCE_API","review");
  need(inputMap.destinations.length===1566&&Object.keys(inputMap.contents).length===855,"map");
  const groups={joint:Object.fromEntries(Object.entries(proofs).map(([k,v])=>[k,{path:v.path,sha256:v.sha256,bytes:v.bytes}]))};
  const binding={
    schema:"p196-profile-transition-image-original-dependency-binding-v1",status:"BOUND_ACTUAL_JOINT_ACCEPTANCE",
    module:MODULE,dependency_count:83,complete_closure_count:84,groups,
    acceptance:{joint:{status:"ACTUAL_ORIGINAL_OFFICIAL_ACCEPTANCE",result_commit:"7071958341626bc1f3b3592a535357c3c46cc74b",root_acceptance_commit:"8c9ad70e73804f4c1628459a3bd606efc86ea906",primary_sha256:proofs.primary.sha256,independent_review_sha256:proofs.independent_review.sha256,official_receipt_sha256:proofs.official.sha256,invocation_sha256:proofs.invocation.sha256,source_sha256:joint.source_sha256,object_sha256:joint.object_sha256,object_bytes:joint.object_bytes}},
    protected_paths:1566,distinct_payloads:855,compiler_calls:0,checker_calls:0
  };
  const bindingPin=put("dependency_binding.json",json(binding));
  const contracts={
    schema:"p196-profile-transition-image-actual-acceptance-contracts-v1",status:"BOUND_ACTUAL_JOINT_ACCEPTANCE",
    source_boundary_commit:sourceCommit,mathematical_source_commit:sourceCommit,module:MODULE,source_sha256:plan.source_sha256,
    dependency_count:83,target_closure:84,currently_accepted_dependencies:83,pending_dependencies:0,
    groups:{joint:{module:joint.module,source_sha256:joint.source_sha256,source_bytes:4829,object_sha256:joint.object_sha256,object_bytes:joint.object_bytes,
      compile_receipt_sha256:proofs.compile.sha256,primary_sha256:proofs.primary.sha256,independent_review_sha256:proofs.independent_review.sha256,accepted_dependencies:82,endpoints:joint.endpoints}},
    source_API_review:{git_blob:"e4542fad60a136d95f540818fd3a2fb79597dd1a",...H(reviewRaw),status:review.status,reviewed_source_commit:sourceCommit}
  };
  put("acceptance_contracts.json",json(contracts));
  const relativeBase="anchored_successor_normalization/native/lean/";
  const newRow={direct_p196_imports:original.direct_imports,module:joint.module,object:relativeBase+joint.module.replaceAll(".","/")+".olean",object_bytes:joint.object_bytes,object_sha256:joint.object_sha256,source:relativeBase+joint.module.replaceAll(".","/")+".lean",source_bytes:4829,source_git_blob:"f00162ffeb6f6b8428900ca1aa09e4165bc02cab",source_sha256:joint.source_sha256};
  const modules=[...original.modules,newRow].sort((a,b)=>a.module<b.module?-1:a.module>b.module?1:0);
  const byName=Object.fromEntries(modules.map(r=>[r.module,r])),reached=new Set(),todo=[joint.module];
  while(todo.length){const n=todo.pop();if(reached.has(n))continue;need(byName[n],"missing graph "+n);reached.add(n);todo.push(...byName[n].direct_p196_imports);}
  need(reached.size===83&&modules.length===83&&!reached.has(MODULE),"83 dependency closure");
  const exactPairs=Object.fromEntries(modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  need(stable(exactPairs)===stable(JSON.parse(sources["accepted_import_pins.json"].raw).accepted_module_pins),"source pair agreement");
  for(const r of original.modules)need(stable(r)===stable(byName[r.module]),"unchanged original row");
  const inventory={
    schema:"p196-profile-transition-image-accepted-import-inventory-v1",status:"BOUND_ACTUAL_ACCEPTED_DEPENDENCIES",
    module:MODULE,source_sha256:plan.source_sha256,source_bytes:plan.source_bytes,direct_imports:[joint.module],direct_p196_imports:[joint.module],
    dependency_count:83,complete_closure_count:84,accepted_dependency_count:83,pending_dependency_count:0,
    accepted_dependency_modules:83,prospective_total_module_closure:84,old_import_compiles:0,old_import_replays:0,
    actual_dependency_binding_sha256:bindingPin.sha256,
    derivation:{original_joint_inventory_sha256:H(jointInventoryRaw).sha256,all_82_original_rows_unchanged:true,added_only_accepted_joint:true,
      original_joint_primary_sha256:proofs.primary.sha256,source_boundary_pins_sha256:sources["accepted_import_pins.json"].sha256,transitive_source_graph_traversed:true,no_extra_unreachable_modules:true},
    modules,execution:{compiler_calls:0,checker_calls:0,native_queries:0,controls:0}
  };
  const inventoryPin=put("harness/import_inventory.json",json(inventory));
  const actualMap=Object.fromEntries(inputMap.destinations.map(r=>[r.path,r.sha256])),aliases={};
  const normalize=name=>name.startsWith("/")?name:ROOT+"/"+name;
  for(const [name,pin] of Object.entries(primary.protected_inputs)){const n=normalize(name);need(actualMap[n]===pin,"official key preserved "+name);aliases[name]={normalized_path:n,sha256:pin};}
  const compile=JSON.parse(proofs.compile.raw),invocation=JSON.parse(proofs.invocation.raw);
  need(stable(primary.protected_inputs)===stable(invocation.protected_before)&&stable(invocation.protected_before)===stable(invocation.protected_after),"original full map");
  for(const [name,pin]of Object.entries(compile.protected_inputs_before))need(actualMap[normalize(name)]===pin,"compile protected");
  for(const r of base.destinations)need(stable(inputMap.destinations.find(x=>x.path===r.path))===stable(r),"original destination descriptor");
  for(const [k,v]of Object.entries(base.contents))need(stable(inputMap.contents[k])===stable(v),"original content descriptor");
  for(const r of modules)need(actualMap[ROOT+"/"+r.source]===r.source_sha256&&actualMap[ROOT+"/"+r.object]===r.object_sha256,"import protection");
  need(!(ROOT+"/"+relativeBase+MODULE.replaceAll(".","/")+".olean" in actualMap),"new object absent");
  const inputs={
    schema:"p196-profile-transition-image-compilation-inputs-v1",status:"FROZEN_ACCEPTED_IMPORTS_ONLY",
    module:MODULE,source_sha256:plan.source_sha256,dependency_count:83,complete_closure_count:84,
    import_inventory_sha256:inventoryPin.sha256,primary_dependency_report_sha256:proofs.primary.sha256,
    protected_files:inputMap.destinations.map(({path,sha256})=>({path,sha256})),
    inherited_original_official_protected_entries:Object.keys(primary.protected_inputs).length,normalized_protected_paths:1566,
    original_joint_compile_protected_entries:Object.keys(compile.protected_inputs_before).length,
    original_joint_official_invocation_sha256:proofs.invocation.sha256,source_api_review_sha256:H(reviewRaw).sha256,
    old_import_compiles:0,old_import_replays:0,new_target_compile_executed:false,actual_dependency_evidence_paths:9,
    current_source_api_review_paths:1,original_normalized_protected_paths:new Set(Object.values(aliases).map(x=>x.normalized_path)).size,
    preserved_original_requirement_paths:1556
  };
  const inputsPin=put("harness/execution_inputs.json",json(inputs));
  const oldInputsPin="03491d3cff74d04d8e8f75fc1fc9836138dcaa9b8024e20cd3725beda38fb4b1";
  const state={source:parentHarness.raw,edits:[]};
  applyEdits(state,[
    ["/tmp/p196_profile_reach_loop_cut_first_compile_staging","/tmp/p196_profile_transition_image_first_compile_staging",1],
    ["profile_reach_loop_cut/first_compile","profile_transition_image/first_compile",2],
    ["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut",MODULE,1],
    [oldInputsPin,inputsPin.sha256,1],
    ['extra["dependency_count"]!=80','extra["dependency_count"]!=83',1],
    ['extra["complete_closure_count"]!=81','extra["complete_closure_count"]!=84',1]
  ]);
  const harnessPin=put("harness/compile_new_module.py",state.source);
  put("harness/endpoint_plan.json",sources["endpoint_plan.json"].raw);
  put("ProfileTransitionImage.lean.txt",source.raw,"e1011987d993089043d160e269e1f4a1aba77536");
  put("independent_source_API_review.json",reviewRaw,"e4542fad60a136d95f540818fd3a2fb79597dd1a");
  const requirements={
    schema:"p196-profile-transition-image-first-compile-restoration-requirements-v1",status:"BOUND_ACTUAL_ACCEPTED_DEPENDENCIES",
    workspace_root:ROOT,mathematical_source_commit:sourceCommit,accepted_dependencies:83,accepted_dependencies_required:83,
    target_closure:84,currently_accepted_dependencies:83,pending_dependencies:0,required_paths:1566,distinct_payloads:855,
    required_bytes:inputMap.destinations.reduce((n,r)=>n+r.bytes,0),unique_bytes:Object.values(inputMap.contents).reduce((n,r)=>n+r.bytes,0),
    destinations:inputMap.destinations,contents:inputMap.contents,
    preserved_base:{path:"history/accepted_joint_official/requirements.json",sha256:H(baseRaw).sha256,paths:1556,distinct_payloads:848,all_required_in_final_union:true,all_original_descriptors_unchanged:true},
    artifacts:base.artifacts,runtime:base.runtime,new_target_object_in_inputs:false,
    downloads_performed:0,restorations_performed:0,compiler_calls:0,checker_calls:0,old_import_compiles:0,old_proof_replays:0
  };
  put("restoration_requirements.json",json(requirements));
  const contract={
    schema:"p196-profile-transition-image-new-compile-contract-v1",status:"BOUND_ACTUAL_JOINT_FIRST_COMPILE_PENDING_REVIEW",
    source_boundary_commit:sourceCommit,source_review_git_blob:"e4542fad60a136d95f540818fd3a2fb79597dd1a",source_review_sha256:H(reviewRaw).sha256,
    module:MODULE,source_sha256:plan.source_sha256,source_bytes:plan.source_bytes,module_count:1,endpoint_count:4,endpoints:plan.qualified_endpoints,
    harness_sha256:harnessPin.sha256,execution_inputs_sha256:inputsPin.sha256,inventory_sha256:inventoryPin.sha256,endpoint_plan_sha256:sources["endpoint_plan.json"].sha256,
    dependency_count:83,complete_closure_count:84,protected_paths:1566,original_joint_protection_keys:1701,
    original_joint_normalized_paths:1537,preserved_joint_restoration_paths:1556,accepted_joint_evidence_copies:9,new_source_review_copies:1,
    first_timeout_seconds:60,per_attempt_maximum_seconds:1200,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,
    command:["python3","-B","profile_transition_image/first_compile/harness/compile_new_module.py",MODULE,"--group","ProfileTransitionImage","--seconds","60","--stack-kib","262144"],
    success_status:"COMPILED_ONLY_OFFICIAL_PENDING",old_import_compiles:0,old_proof_replays:0,target_source_installed:false,target_compiled:false,official_replays:0,formal_acceptance:false,native_queries:0,P196:"UNRESOLVED"
  };
  put("first_compile_contract.json",json(contract));
  const sm=JSON.parse(sources["source_manifest.json"].raw);const sourceBlobs=Object.fromEntries(sm.files.map(r=>[r.path,r.git_blob]));
  for(const [p,r]of Object.entries(sources))put("history/source_preparation/"+p,r.raw,r.git_blob||sourceBlobs[p]);
  put("history/accepted_joint_compile/import_inventory.json",jointInventoryRaw);
  put("history/accepted_joint_official/requirements.json",baseRaw,"aedb4e6280f2efc28e9da1b966685cd52701bb6b");
  put("history/accepted_loop_cut_compile/compile_new_module.py",parentHarness.raw,parentHarness.git_blob);
  for(const r of Object.values(proofs))put(r.path,r.raw,r.git_blob);
  put("original_joint_protection_aliases.json",json({schema:"p196-transition-image-preserved-joint-protection-aliases-v1",original_keys:1701,normalized_paths:1537,aliases}));
  put("protection_derivation.json",json({schema:"p196-transition-image-protection-derivation-v1",original_joint_primary_sha256:proofs.primary.sha256,
    original_joint_invocation_sha256:proofs.invocation.sha256,original_compile_sha256:proofs.compile.sha256,
    original_requirements_sha256:H(baseRaw).sha256,original_protected_keys:1701,normalized_original_official_paths:1537,
    original_compile_keys:1254,all_original_requirements_paths:1556,new_evidence_aliases:9,new_source_review_aliases:1,final_paths:1566,distinct_payloads:855,
    original_rows_byte_identity_checked:true,all_original_payload_descriptors_unchanged:true,all_83_source_object_pairs_in_protection_map:true,
    new_target_source_installed:false,new_target_object_in_inputs:false,proof_calls:0,restoration_calls:0}));
  put("harness_derivation.json",json({schema:"p196-transition-image-first-compile-harness-derivation-v1",parent_sha256:parentHarness.sha256,result_sha256:harnessPin.sha256,operation_count:state.edits.length,replacement_count:state.edits.reduce((n,r)=>n+r.positions.length,0),edits:state.edits,old_compiler_limits_and_functions_unchanged:true,executions:0}));
  return {files,binding,contracts,inventory,inputs,requirements,contract,harnessDerivation:state,aliases,proof_calls:0};
}
