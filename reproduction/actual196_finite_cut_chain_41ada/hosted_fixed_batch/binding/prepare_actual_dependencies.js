function prepareFixedCutBaseData(source, actual, hash, size) {
  "use strict";
  const need=(ok,name)=>{if(!ok)throw Error(name);};
  const dump=value=>JSON.stringify(value,null,2)+"\n";
  const canonical=value=>Array.isArray(value)?value.map(canonical):value&&typeof value==="object"?Object.fromEntries(Object.keys(value).sort().map(k=>[k,canonical(value[k])])):value;
  const same=(a,b,name)=>need(JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),name);
  const ROOT="/workspace/scratch/41adaf5a294f/";
  const LOOP="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut";
  const old=JSON.parse(source["reference/known_80_import_inventory.json"]);
  const parent=JSON.parse(actual.loop_official_requirements);
  const original=JSON.parse(source["reference/known_1040_requirements.json"]);
  const primary=JSON.parse(actual.primary),review=JSON.parse(actual.independent_review);
  const roles=JSON.parse(actual.evidence_roles).roles;
  need(primary.status==="PASS"&&primary.modules.length===1&&primary.fresh_kernel_replays===1&&
       primary.fresh_endpoint_audits===1&&primary.incomplete_modules===0,"Genuine accepted LoopCut one/one");
  need(review.status==="PASS_ONE_MODULE_ONE_ENDPOINT"&&review.accepted_primary_sha256===hash(actual.primary)&&
       review.accepted_primary_commit===actual.original_result_commit&&review.object_sha256===primary.modules[0].object_sha256,
       "Exact Root full acceptance");
  need(old.modules.length===80&&parent.required_paths===parent.destinations.length&&
       parent.distinct_payloads===Object.keys(parent.contents).length,"Original exact inventories");
  const expected=Object.fromEntries(old.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  same(primary.accepted_module_pins,expected,"All original eighty pairs unchanged");
  for(const [key,row]of Object.entries(original.contents))same(parent.contents[key],row,"Original payload locator unchanged");
  same(parent.artifacts,original.artifacts,"Original artifacts retained");
  same(parent.runtime,original.runtime,"Original runtime retained");
  const target=primary.modules[0], stem="anchored_successor_normalization/native/lean/"+LOOP.replaceAll(".","/");
  const rows=old.modules.map(r=>({...r}));
  rows.push({module:LOOP,direct_p196_imports:["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth"],
    source:stem+".lean",source_sha256:target.source_sha256,source_bytes:3167,
    source_git_blob:"6a8e9529482f57e87e9b610004149b9bc9134ad1",
    object:stem+".olean",object_sha256:target.object_sha256,object_bytes:target.object_bytes,
    object_git_blob:"590bd6769566d77907e3bacf37ad0cb2e730a975"});
  need(new Set(rows.map(r=>r.module)).size===81,"Exactly eighty-one distinct accepted dependencies");
  const resultPrefix="reproduction/actual196_profile_reach_loop_cut_41ada/accepted_result";
  const bindingRoles={};
  for(const [role,descriptor]of Object.entries(roles)){
    need(typeof actual[role]==="string"&&hash(actual[role])===descriptor.sha256&&size(actual[role])===descriptor.bytes,
         "Exact accepted role bytes "+role);
    let path=descriptor.original_path;
    if(role==="primary")path=ROOT+"profile_reach_loop_cut/accepted_result/verification.json";
    if(role==="compile"||role==="compiler_log")path=ROOT+"profile_reach_loop_cut/first_compile/compile_history/ProfileReachLoopCut/attempt_0001/"+
       (role==="compile"?"receipt.json":"compiler.log");
    need(typeof path==="string"&&path.startsWith(ROOT),"Canonical restored original role path");
    bindingRoles[role]={...descriptor,path,published_path:resultPrefix+"/"+descriptor.path,
      repository:"taco-jpg/p196-algorithm",commit:actual.original_result_commit};
  }
  bindingRoles.source={path:ROOT+stem+".lean",sha256:target.source_sha256,bytes:3167,
    git_blob:"6a8e9529482f57e87e9b610004149b9bc9134ad1",repository:"taco-jpg/p196-algorithm",
    commit:actual.original_result_commit,published_path:resultPrefix+"/sources/"+LOOP.replaceAll(".","/")+".lean.txt"};
  bindingRoles.object={path:ROOT+stem+".olean",sha256:target.object_sha256,bytes:target.object_bytes,
    git_blob:"590bd6769566d77907e3bacf37ad0cb2e730a975",repository:"taco-jpg/p196-algorithm",
    commit:actual.original_result_commit,published_path:resultPrefix+"/objects/"+LOOP.replaceAll(".","/")+".olean"};
  bindingRoles.independent_review={path:ROOT+"profile_reach_loop_cut/accepted_result/independent_full_acceptance.json",
    sha256:hash(actual.independent_review),bytes:size(actual.independent_review),
    git_blob:"a54f6e5609985c4171332491a023724dc44504a4",repository:"taco-jpg/p196-algorithm",
    commit:actual.root_acceptance_commit,
    published_path:"reproduction/actual196_profile_reach_loop_cut_41ada/independent_full_acceptance/independent_review.json"};

  const destinations=Object.fromEntries(parent.destinations.map(r=>[r.path,{...r}]));
  need(Object.keys(destinations).length===parent.destinations.length,"No duplicate original destination");
  const contents={...parent.contents},added=[];
  for(const [role,r]of Object.entries(bindingRoles)){
    need(r.path.startsWith(ROOT)&&!r.path.includes("/../"),"Owned evidence destination "+role);
    const existing=destinations[r.path];
    if(existing)need(existing.sha256===r.sha256&&existing.bytes===r.bytes,"Existing exact original evidence "+role);
    else{
      destinations[r.path]={path:r.path,sha256:r.sha256,bytes:r.bytes,content_key:r.sha256};
      added.push({role,path:r.path,sha256:r.sha256,bytes:r.bytes});
    }
    if(contents[r.sha256])need(contents[r.sha256].sha256===r.sha256&&contents[r.sha256].bytes===r.bytes,
                              "Exact existing payload "+role);
    else contents[r.sha256]={kind:"git_blob",repository:r.repository,blob:r.git_blob,
      sha256:r.sha256,bytes:r.bytes,commit:r.commit,path:r.published_path};
  }
  const compile=JSON.parse(actual.compile),invocation=JSON.parse(actual.invocation);
  const required={};
  for(const map of [compile.protected_inputs_before,invocation.protected_before])
    for(const [raw,pin]of Object.entries(map)){
      const path=raw.startsWith("/")?raw:ROOT+raw;
      need(path.startsWith(ROOT)&&(!required[path]||required[path]===pin),"No conflicting original protection");
      required[path]=pin;
      need(destinations[path]?.sha256===pin,"Every original protection retained "+path);
    }
  for(const row of rows)for(const key of ["source","object"])
    need(destinations[ROOT+row[key]]?.sha256===row[key+"_sha256"]&&
         destinations[ROOT+row[key]]?.bytes===row[key+"_bytes"],"Accepted pair exact custody");
  const sorted=Object.values(destinations).sort((a,b)=>a.path.localeCompare(b.path));
  const inventory={schema:"p196-fixed-cut-chain-actual-base-import-inventory-v1",
    status:"EXACT_ALREADY_ACCEPTED_EIGHTY_ONE_DEPENDENCIES",
    first_target_module:"P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCutExactness",
    accepted_dependency_modules:81,prospective_total_module_closure:82,
    original_eighty_inventory_sha256:hash(source["reference/known_80_import_inventory.json"]),
    loop_primary_sha256:hash(actual.primary),loop_full_acceptance_sha256:hash(actual.independent_review),
    modules:rows.sort((a,b)=>a.module.localeCompare(b.module)),
    old_import_compiles:0,old_import_replays:0,new_stage_objects:[]};
  const binding={schema:"p196-fixed-cut-chain-actual-loop-dependency-binding-v1",
    status:"BOUND_ACTUAL_ORIGINAL_LOOP_CUT_FULL_ACCEPTANCE",accepted_dependency_count:81,
    module:LOOP,root_acceptance_commit:actual.root_acceptance_commit,
    original_result_commit:actual.original_result_commit,original_run_id:primary.official_execution_run,
    original_job_id:primary.official_execution_job,original_run_attempt:primary.official_execution_attempt,
    roles:bindingRoles,old_proof_replays:0,new_target_calls:0};
  const inputs={schema:"p196-fixed-cut-chain-actual-base-execution-inputs-v1",
    status:"FROZEN_ACCEPTED_IMPORTS_ONLY",dependency_count:81,complete_closure_count:82,
    first_target_module:inventory.first_target_module,import_inventory_sha256:hash(dump(inventory)),
    actual_loop_binding_sha256:hash(dump(binding)),original_known_input_rows:1040,
    original_official_protection_keys:Object.keys(invocation.protected_before).length,
    original_compile_protection_keys:Object.keys(compile.protected_inputs_before).length,
    original_normalized_protection_paths:Object.keys(required).length,
    protected_files:sorted.map(r=>({path:r.path,sha256:r.sha256,bytes:r.bytes})),
    no_new_stage_source_or_object_restored:true,old_import_compiles:0,old_proof_replays:0};
  const requirements={schema:"p196-fixed-cut-chain-original-accepted-base-restoration-requirements-v1",
    status:"EXACT_LOCATORS_ONLY_NO_RESTORATION",workspace_root:ROOT.slice(0,-1),
    source_preparation_commit:"a9158199892740a055c35716ce03814bf5732abd",
    execution_inputs_sha256:hash(dump(inputs)),accepted_dependencies:81,target_closure:82,
    required_paths:sorted.length,distinct_payloads:Object.keys(contents).length,
    required_bytes:sorted.reduce((n,r)=>n+r.bytes,0),
    unique_bytes:Object.values(contents).reduce((n,r)=>n+r.bytes,0),
    destinations:sorted,contents,artifacts:parent.artifacts,runtime:parent.runtime,
    original_known_requirements_sha256:hash(source["reference/known_1040_requirements.json"]),
    actual_accepted_loop_official_requirements_sha256:hash(actual.loop_official_requirements),
    original_loop_input_paths:parent.required_paths,original_loop_payloads:parent.distinct_payloads,
    original_input_paths_unchanged:true,original_payload_locators_unchanged:true,
    original_actual_evidence_paths_added:added,
    actual_loop_primary_sha256:hash(actual.primary),actual_loop_full_acceptance_sha256:hash(actual.independent_review),
    new_runtime_destination:ROOT+"profile_cut_chain/fixed_batch/hosted_runtime",
    new_stage_source_or_object_in_inputs:false,
    downloads_performed:0,restorations_performed:0,compiler_calls:0,checker_calls:0,old_proof_replays:0,
    native_queries:0,actual_new_stage_acceptance:null};
  return {base_binding:dump(binding),base_import_inventory:dump(inventory),
    base_execution_inputs:dump(inputs),requirements:dump(requirements),
    metadata:{status:"EXACT_ACCEPTED_LOOP_BASE_DATA_PREPARED",accepted_dependencies:81,
      first_closure:82,protected_paths:sorted.length,payloads:Object.keys(contents).length,
      original_paths_preserved:parent.required_paths,added_original_evidence_paths:added.length,
      old_import_compiles:0,old_proof_replays:0,renderer_calls:0,target_calls:0}};
}
