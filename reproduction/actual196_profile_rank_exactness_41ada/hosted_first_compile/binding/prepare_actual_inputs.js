function bindRankExactnessInputs(context, sha256, byteLength) {
  "use strict";
  const need=(ok,message)=>{if(!ok)throw Error(message);};
  const copy=x=>JSON.parse(JSON.stringify(x));
  const canonical=x=>JSON.stringify(x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(y=>JSON.parse(canonical(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canonical(x[k]))])));
  const dump=x=>JSON.stringify(x,null,2)+"\n";
  const root="/workspace/scratch/41adaf5a294f", owned=root+"/profile_rank_exactness/first_compile";
  const old=context.original_files, fixed=JSON.parse(old["dependency_contract.unbound.json"]);
  need(sha256(old["dependency_contract.unbound.json"])==="a8b16665571f56c9e31a7a0a2e5200adc2679354a4110bf9d387c201d139c727","Exact reviewed original dependency contract");
  need(sha256(old["harness/import_inventory.unbound.json"])==="30e4bc248a8b5a5fd3eee64d28f55685adfec1e13730cce9f9610a8dc8c928dc","Exact original 81-row import inventory");
  need(sha256(old["harness/execution_inputs.unbound.json"])==="49a88f96f4edd1275509d2815d8a373b38276cbdda58710bc33b1ba5b5ed3b89","Exact original 832 known protections");
  need(sha256(old["ProfileRankExactness.lean.txt"])===fixed.source_sha256&&byteLength(old["ProfileRankExactness.lean.txt"])===3987,"Unchanged reviewed composition source");
  const originalInventory=JSON.parse(old["harness/import_inventory.unbound.json"]);
  const originalInputs=JSON.parse(old["harness/execution_inputs.unbound.json"]);
  const originalEndpoint=JSON.parse(old["harness/endpoint_plan.json"]);
  const base=JSON.parse(context.base_requirements_raw);
  need(sha256(context.base_requirements_raw)==="e8178ececfb53dabb4e34db038b5635bf917bb5a01d6c653a64f5da1790054b1","Exact accepted original Rank restoration descriptors");
  const files={}, git={}, protectedMap=new Map(), pairs=new Map(), locatorMap=new Map(), declarations={};
  function absolute(name){
    need(typeof name==="string"&&!name.includes("\\")&&!name.split("/").includes(".."),"Canonical protection path");
    const path=name.startsWith("/")?name:root+"/"+name;
    need(path.startsWith(root+"/")&&!path.slice(root.length+1).split("/").some(x=>x===""||x==="."||x===".."),"Owned exact protection path");
    return path;
  }
  function addProtected(name,hash){
    const path=absolute(name);need(/^[a-f0-9]{64}$/.test(hash),"Actual protected SHA256");
    need(!protectedMap.has(path)||protectedMap.get(path)===hash,"Conflicting accepted protection "+path);protectedMap.set(path,hash);
  }
  function addMap(map){need(map&&typeof map==="object"&&!Array.isArray(map),"Original accepted protection map");for(const[p,h]of Object.entries(map))addProtected(p,h);}
  function register(path,hash,bytes,content,origin){
    path=absolute(path);need(Number.isSafeInteger(bytes)&&bytes>=0&&content.sha256===hash&&content.bytes===bytes,"Exact restoration locator identity");
    const prior=locatorMap.get(path);need(!prior||(prior.sha256===hash&&prior.bytes===bytes),"Conflicting restored bytes "+path);
    if(!prior)locatorMap.set(path,{path,sha256:hash,bytes,content_key:hash,content:copy(content),origin});
  }
  for(const source of context.locator_sources){
    const req=source.requirements;
    need(canonical(req.artifacts)===canonical(base.artifacts)&&canonical(req.runtime)===canonical(base.runtime),"Unchanged original bootstrap/runtime descriptors");
    for(const row of req.destinations){const content=req.contents[row.content_key];need(row.sha256===row.content_key&&content,"Complete source locator");register(row.path,row.sha256,row.bytes,content,source.commit);}
  }
  function rawLocator(path,raw,blob,origin){
    need(/^[a-f0-9]{40}$/.test(blob),"Original immutable Git blob required");
    register(path,sha256(raw),byteLength(raw),{kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob,sha256:sha256(raw),bytes:byteLength(raw),commit:origin.commit,path:origin.path},origin.commit);
  }
  for(const row of originalInputs.protected_files)addProtected(row.path,row.sha256);
  for(const row of base.destinations)addProtected(row.path,row.sha256);
  for(const entry of context.known_additional_locators)register(entry.path,entry.sha256,entry.bytes,entry.content,entry.origin);
  const contracts=copy(context.acceptance_contracts_unbound), binding={schema:"p196-rank-exactness-original-dependency-binding-v1",status:"BOUND_ACTUAL_RANK_DEPTH_ACCEPTANCE",module:fixed.module,dependency_count:81,complete_closure_count:82,groups:{}};
  for(const group of ["rank","depth"]){
    const provided=context.groups[group], contract=contracts.groups[group], dep=fixed.dependencies[group];
    need(provided&&provided.root_acceptance_commit&&/^[a-f0-9]{40}$/.test(provided.root_acceptance_commit),"Genuine independent acceptance required: "+group);
    const roles=["primary","official","invocation","compile","compiler_log","kernel_log","audit_log","audit_query","independent_review"];
    need(canonical(Object.keys(provided.raw).sort())===canonical([...roles].sort()),"Exactly nine original evidence roles");
    binding.groups[group]={};
    for(const role of roles){
      const raw=provided.raw[role],pin=provided.pins[role];need(typeof raw==="string"&&pin&&sha256(raw)===pin.sha256&&byteLength(raw)===pin.bytes,"Exact original role "+group+"/"+role);
      const suffix=["primary","official","invocation","compile","independent_review"].includes(role)?".json":role==="audit_query"?".lean.txt":".log";
      const path="proofs/"+group+"/"+role+suffix;files[path]=raw;git[path]=pin.git_blob;
      binding.groups[group][role]={path,sha256:pin.sha256,bytes:pin.bytes};
      const destination=owned+"/actual_dependency_evidence/"+group+"/"+role+suffix;
      need(/^[a-f0-9]{40}$/.test(pin.commit)&&typeof pin.path==="string"&&pin.path.startsWith("reproduction/"),"Exact original role provenance");
      rawLocator(destination,raw,pin.git_blob,{commit:pin.commit,path:pin.path});addProtected(destination,pin.sha256);
    }
    const primary=JSON.parse(provided.raw.primary), official=JSON.parse(provided.raw.official), invocation=JSON.parse(provided.raw.invocation), compile=JSON.parse(provided.raw.compile), acceptance=JSON.parse(provided.raw.independent_review);
    const row=primary.modules?.[0];need(primary.status==="PASS"&&primary.module_count===1&&primary.fresh_kernel_replays===1&&primary.fresh_endpoint_audits===dep.required_official_endpoint_count&&primary.incomplete_modules===0&&primary.accepted_dependency_modules===79,"Actual full accepted module scope");
    need(primary.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&primary.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&primary.helper_sha256==="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c","Accepted tools unchanged");
    need(row?.module===dep.module&&row.source_sha256===dep.source.sha256&&row.object_sha256===dep.object.sha256&&row.object_bytes===dep.object.bytes,"Original compiled source/object unchanged");
    need(sha256(provided.raw.compile)===dep.compile_receipt.sha256&&compile.status==="COMPILER_SUCCESS"&&compile.returncode===0&&compile.object_sha256===dep.object.sha256,"Original successful compiler receipt");
    need(official.status==="PASS"&&invocation.status==="PASS"&&official.module===dep.module&&invocation.module===dep.module&&invocation.official_replays===1&&invocation.fresh_endpoint_audits===dep.required_official_endpoint_count,"Original official success required");
    need(row.official_receipt_sha256===sha256(provided.raw.official)&&row.invocation_receipt_sha256===sha256(provided.raw.invocation)&&invocation.official_receipt_sha256===sha256(provided.raw.official),"Actual original receipt linkage");
    need(typeof acceptance.status==="string"&&acceptance.status.startsWith("PASS_")&&acceptance.primary_sha256===sha256(provided.raw.primary)&&acceptance.source_sha256===dep.source.sha256&&acceptance.object_sha256===dep.object.sha256&&acceptance.official_receipt_sha256===sha256(provided.raw.official)&&acceptance.invocation_receipt_sha256===sha256(provided.raw.invocation),"Independent actual acceptance points to exact originals");
    const closure={...primary.accepted_module_pins,[dep.module]:{source:dep.source.sha256,object:dep.object.sha256}};
    need(Object.keys(primary.accepted_module_pins).length===79&&Object.keys(closure).length===80&&canonical(official.before)===canonical(closure)&&canonical(official.after)===canonical(closure)&&canonical(invocation.expected_closure)===canonical(closure),"Original complete 80-module closure");
    need(canonical(invocation.protected_before)===canonical(invocation.protected_after)&&canonical(compile.protected_inputs_before)===canonical(compile.protected_inputs_after)&&compile.protected_inputs_unchanged===true,"All actual protections remain unchanged");
    for(const[name,pair]of Object.entries(closure)){need(!pairs.has(name)||canonical(pairs.get(name))===canonical(pair),"Conflicting shared dependency "+name);pairs.set(name,pair);}
    addMap(primary.protected_inputs);addMap(invocation.protected_before);addMap(compile.protected_inputs_before);
    contract.primary_sha256=sha256(provided.raw.primary);contract.independent_review_sha256=sha256(provided.raw.independent_review);
    declarations[group]={status:"ACTUAL_ORIGINAL_OFFICIAL_ACCEPTANCE",result_commit:provided.result_commit,root_acceptance_commit:provided.root_acceptance_commit,primary_sha256:contract.primary_sha256,independent_review_sha256:contract.independent_review_sha256,official_receipt_sha256:sha256(provided.raw.official),invocation_sha256:sha256(provided.raw.invocation),source_sha256:dep.source.sha256,object_sha256:dep.object.sha256,object_bytes:dep.object.bytes};
  }
  need(pairs.size===81&&originalInventory.modules.length===81,"Exactly 81 accepted dependencies");
  const inventory=copy(originalInventory);
  inventory.status="BOUND_ACTUAL_ACCEPTED_DEPENDENCIES";inventory.accepted_dependency_modules=81;inventory.compiled_pending_official_modules=0;inventory.actual_accepted_dependency_count_after_binding=81;
  inventory.official_report_pins={rank:declarations.rank.primary_sha256,depth:declarations.depth.primary_sha256};
  for(const row of inventory.modules){
    need(canonical(pairs.get(row.module))===canonical({source:row.source_sha256,object:row.object_sha256}),"Unchanged exact original import pair");
    if(row.dependency_key){row.official_receipt_sha256=declarations[row.dependency_key].official_receipt_sha256;row.official_acceptance_status="PASS";}
    addProtected(row.source,row.source_sha256);addProtected(row.object,row.object_sha256);
  }
  const targetObject=root+"/anchored_successor_normalization/native/lean/"+fixed.module.replaceAll(".","/")+".olean";
  need(!protectedMap.has(targetObject),"No new target object in restored inputs");
  const requirements=copy(base),contents=copy(base.contents),destinations=[];
  for(const[path,hash]of [...protectedMap].sort(([a],[b])=>a<b?-1:a>b?1:0)){
    const locator=locatorMap.get(path);need(locator&&locator.sha256===hash,"Missing exact accepted locator "+path);
    if(contents[hash])need(contents[hash].bytes===locator.bytes,"Shared content size conflict");
    else contents[hash]=copy(locator.content);
    destinations.push({path,sha256:hash,bytes:locator.bytes,content_key:hash});
  }
  const used=new Set(destinations.map(x=>x.content_key));
  need(Object.keys(base.contents).every(h=>used.has(h)),"Every original payload retained");
  requirements.schema="p196-profile-rank-exactness-hosted-restoration-requirements-v1";requirements.status="SOURCE_ONLY_EXACT_ACCEPTED_DEPENDENCIES_BOUND";
  requirements.destinations=destinations;requirements.contents=Object.fromEntries(Object.entries(contents).filter(([h])=>used.has(h)).sort(([a],[b])=>a<b?-1:a>b?1:0));
  requirements.required_paths=destinations.length;requirements.distinct_payloads=Object.keys(requirements.contents).length;
  requirements.required_bytes=destinations.reduce((s,r)=>s+r.bytes,0);requirements.unique_bytes=Object.values(requirements.contents).reduce((s,r)=>s+r.bytes,0);
  requirements.accepted_dependencies=81;requirements.target_closure=82;requirements.new_target_object_in_inputs=false;requirements.compile_preparation_commit="b2952f6b094cbcb664748fc3697ee4d61c8b8204";
  requirements.downloads_performed=0;requirements.restorations_performed=0;requirements.compiler_calls=0;requirements.checker_calls=0;requirements.old_proof_replays=0;
  requirements.local_installation_state="NO_RANK_EXACTNESS_TARGET_INSTALLATION_RECORDED";requirements.local_target_compiler_dispatched=false;
  const inputs=copy(originalInputs);
  inputs.schema="p196-profile-rank-exactness-compilation-inputs-v1";inputs.status="FROZEN_ACCEPTED_IMPORTS_ONLY";inputs.fully_accepted_dependency_count=81;inputs.pending_official_dependency_count=0;
  inputs.import_inventory_sha256=sha256(dump(inventory));inputs.primary_dependency_report_sha256=declarations.rank.primary_sha256;
  inputs.primary_dependency_reports={rank:declarations.rank.primary_sha256,depth:declarations.depth.primary_sha256};
  inputs.official_dependency_acceptance=declarations;inputs.protection_scope="COMPLETE_ACTUAL_RANK_DEPTH_PRIMARY_INVOCATION_COMPILE_AND_KNOWN_INPUT_UNION";
  inputs.protected_files=[...protectedMap].sort(([a],[b])=>a<b?-1:a>b?1:0).map(([path,sha256])=>({path,sha256}));inputs.complete_actual_protected_file_count=inputs.protected_files.length;
  const endpoint=copy(originalEndpoint);endpoint.status="UNCOMPILED_ALL_81_DEPENDENCIES_ACTUALLY_ACCEPTED";endpoint.compiled_pending_official_modules=0;endpoint.accepted_dependency_modules=81;endpoint.official_dependency_acceptance=declarations;endpoint.pending_or_unaccepted_P196_dependencies=[];
  contracts.status="BOUND_ACTUAL_RANK_DEPTH_ACCEPTANCE";contracts.currently_accepted_dependencies=81;contracts.pending_dependencies=0;
  binding.acceptance=declarations;binding.protected_paths=inputs.protected_files.length;binding.distinct_payloads=requirements.distinct_payloads;binding.compiler_calls=0;binding.checker_calls=0;
  const template=old["harness/compile_new_module.py.template"];
  need(sha256(template)==="2c7f44677b8867197412bd5aa8d245c492a4b1598a645bf2bdbb361a29404946"&&template.split("__ACTUAL_EXECUTION_INPUTS_SHA256__").length===2,"Single unchanged reviewed harness placeholder");
  const inputRaw=dump(inputs),harness=template.replace("__ACTUAL_EXECUTION_INPUTS_SHA256__",sha256(inputRaw));
  requirements.execution_inputs_sha256=sha256(inputRaw);
  need(harness.replace(sha256(inputRaw),"__ACTUAL_EXECUTION_INPUTS_SHA256__")===template,"Exact harness literal inverse");
  files["compile_source/ProfileRankExactness.lean.txt"]=old["ProfileRankExactness.lean.txt"];
  files["compile_source/independent_source_API_review.json"]=old["source_api_review.json"];
  files["compile_source/harness/compile_new_module.py"]=harness;files["compile_source/harness/execution_inputs.json"]=inputRaw;
  files["compile_source/harness/import_inventory.json"]=dump(inventory);files["compile_source/harness/endpoint_plan.json"]=dump(endpoint);
  files["acceptance_contracts.json"]=dump(contracts);files["dependency_binding.json"]=dump(binding);files["requirements.json"]=dump(requirements);
  return {schema:"p196-rank-exactness-actual-source-binding-v1",status:"ACTUAL_DEPENDENCIES_BOUND_SOURCE_ONLY_NO_COMPILER",files,git,protected_paths:protectedMap.size,distinct_payloads:requirements.distinct_payloads,accepted_dependencies:81,target_closure:82,declarations,compile_contract:null,actual_target_calls:0,original_artifact_reads:0,proof_calls:0};
}
