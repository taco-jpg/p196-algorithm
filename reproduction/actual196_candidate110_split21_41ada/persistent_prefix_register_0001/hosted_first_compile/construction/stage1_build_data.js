function constructPersistentRegisterData(I, source, peer, root, originalFiles, directory, prerequisites, task, H) {
  const clone = x => JSON.parse(JSON.stringify(x));
  const get = p => JSON.parse(I[p].raw);
  const replacements = [
    ["DepthThreeAliasSeparation0001",task.short],
    ["depth_three_alias_separation_0001",task.snake],
    ["depth-three-alias-separation-0001",task.kebab],
    ["DEPTH_THREE_ALIAS_SEPARATION_0001","PERSISTENT_PREFIX_REGISTER_0001"],
    ["depth_three_alias","persistent_prefix_register"]
  ];
  const rename = s => replacements.reduce((v,[a,b])=>v.split(a).join(b),s);
  const names = x => typeof x === "string" ? rename(x) : Array.isArray(x) ? x.map(names) :
    x && typeof x === "object" ? Object.fromEntries(Object.entries(x).map(([k,v])=>[rename(k),names(v)])) : x;
  const O = {};
  const put = (path,value) => {
    const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n";
    return O[path]={raw,pin:H.pinText(raw),value:typeof value==="string"?undefined:value,new_raw:true};
  };
  const alias = (path,row) => O[path]={raw:row.raw,pin:clone(row.pin),new_raw:false,origin:row.origin};
  const desc = (path,git=false) => ({path,bytes:O[path].pin.bytes,sha256:O[path].pin.sha256,...(git?{git_blob:O[path].pin.git_blob}:{})});
  const C = {short:task.short,snake:task.snake,kebab:task.kebab,module:task.module,namespace:task.namespace,
    package:"reproduction/actual196_candidate110_split21_41ada/"+task.snake+"/hosted_first_compile",
    runtime:"/workspace/scratch/41adaf5a294f/"+task.snake+"/first_compile",
    branch:"research/41ada-"+task.kebab+"-first-compile",
    workflow_path:".github/workflows/research-41ada-"+task.kebab+"-first-compile.yml",
    endpoints:task.endpoint_names.map(e=>task.namespace+"."+e),
    source_API_aggregate_status:JSON.parse(peer.raw).status,
    source_API_target_selector:"generic_donor",
    Root_source_API_status:JSON.parse(root.raw).status,
    official_timeouts:{official_kernel_replay:task.kernel_seconds,imported_axiom_audit:task.audit_seconds}};
  alias("compile_source/"+task.short+".lean.txt",source);
  alias("compile_source/independent_source_API_review.json",peer);
  alias("reference/current_Root_source_API_review.json",root);
  alias("accepted_imports.json",I["accepted_imports.json"]);
  const rows=get("source_manifest.json").files;
  for(const p of ["reference/current_custody_inventory.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","download_bootstrap_artifacts.py","restore_runtime_portable.py"]){
    const r=rows.find(r=>r.path===p);if(!r)throw Error("Missing exact accepted donor support "+p);
    O[p]={pin:{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},raw:I[p]?.raw,new_raw:false,origin:{commit:task.donor.commit,path:task.donor.prefix+"/"+p}};
  }
  for(const p of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]) O["helpers/"+p]=clone(O[p]);
  const inv=names(get("reference/accepted_source_inventory.json"));
  Object.assign(inv,{module:task.module,source_sha256:task.source.sha256,source_bytes:task.source.bytes,
    source_review_commit:task.independent_API_commit,Root_source_API_commit:task.root_API_commit,
    donor_source_inventory:{commit:task.donor.commit,...I["reference/accepted_source_inventory.json"].pin}});
  put("reference/accepted_source_inventory.json",inv);
  const runtimeInv=names(get("compile_source/harness/import_inventory.json"));
  Object.assign(runtimeInv,{module:task.module,source_sha256:task.source.sha256,source_bytes:task.source.bytes,source_inventory_sha256:O["reference/accepted_source_inventory.json"].pin.sha256});
  put("compile_source/harness/import_inventory.json",runtimeInv);
  const ep=names(get("compile_source/harness/endpoint_plan.json"));
  Object.assign(ep,{module:task.module,namespace:task.namespace,endpoint_count:5,endpoints:C.endpoints.map(q=>({name:q.split(".").pop(),qualified_name:q,compiled:false,official_audited:false})),source:clone(task.source)});
  put("compile_source/harness/endpoint_plan.json",ep);
  const oldReq=get("requirements.json"), req=names(oldReq);
  Object.assign(req,{compile_preparation_commit:task.source_commit,destinations:[],contents:{}});
  for(const row of oldReq.destinations){
    const content=clone(oldReq.contents[row.content_key]), destination=names(row);
    if(content.package_path){
      content.package_path=rename(content.package_path);
      const f=O[content.package_path];if(!f)throw Error("Current fixture absent "+content.package_path);
      Object.assign(content,{blob:f.pin.git_blob,sha256:f.pin.sha256,bytes:f.pin.bytes,
        origin:"EXACT_CURRENT_REGISTER_SOURCE_API_OR_UNCHANGED_ACCEPTED_IMPORT_EVIDENCE"});
      Object.assign(destination,{sha256:content.sha256,bytes:content.bytes,content_key:content.sha256});
    }
    req.destinations.push(destination);req.contents[destination.content_key]=content;
  }
  Object.assign(req,{required_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,
    required_bytes:req.destinations.reduce((s,r)=>s+r.bytes,0),unique_bytes:Object.values(req.contents).reduce((s,r)=>s+r.bytes,0)});
  put("requirements.json",req);
  const index=names(get("checkout_payload_index.json"));
  index.entries=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  const treeBytes=[];
  for(const e of index.entries){
    treeBytes.push(...H.utf8Bytes("100644 "+e.sha256+"\0"));
    for(let i=0;i<40;i+=2)treeBytes.push(parseInt(e.git_blob.slice(i,i+2),16));
  }
  Object.assign(index,{git_tree:H.sha1Bytes([...H.utf8Bytes("tree "+treeBytes.length+"\0"),...treeBytes]),
    entry_count:index.entries.length,direct_content_rows:index.entries.length,
    total_payload_bytes:index.entries.reduce((s,r)=>s+r.bytes,0),
    direct_content_bytes:index.entries.reduce((s,r)=>s+r.bytes,0),
    maximum_payload_bytes:Math.max(...index.entries.map(r=>r.bytes)),
    origin_requirements:desc("requirements.json"),requirements_sha256:O["requirements.json"].pin.sha256});
  put("checkout_payload_index.json",index);
  const transport=names(get("checkout_transport_contract.json"));
  Object.assign(transport,{scope:"First strict compile of the unchanged generic prefix-register source, then same-object kernel and fresh five-endpoint audit on the accepted Core closure",
    endpoint_count:5,source_bytes:task.source.bytes,source_sha256:task.source.sha256,original_reviewed_source_commit:task.source_commit,
    requirements:desc("requirements.json",true),
    checkout:{relative_directory:"checkout_payloads",git_tree:index.git_tree,unique_payloads:index.entry_count,
      total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,index:desc("checkout_payload_index.json")},
    donor:{commit:task.donor.commit,requirements:I["requirements.json"].pin,checkout:I["checkout_payload_index.json"].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2}});
  put("checkout_transport_contract.json",transport);
  const execution=names(get("compile_source/harness/execution_inputs.json"));
  Object.assign(execution,{module:task.module,source_sha256:task.source.sha256,source_bytes:task.source.bytes,
    import_inventory_sha256:O["compile_source/harness/import_inventory.json"].pin.sha256,requirements_sha256:O["requirements.json"].pin.sha256,
    protected_files:req.destinations.map(({path,bytes,sha256})=>({path,sha256,bytes}))});
  put("compile_source/harness/execution_inputs.json",execution);
  const pv=JSON.parse(peer.raw),rv=JSON.parse(root.raw),pick=(x,ks)=>Object.fromEntries(ks.map(k=>{if(!(k in x))throw Error("Missing exact current API selector "+k);return[k,clone(x[k])];}));
  const contracts=names(get("acceptance_contracts.json"));
  contracts.source_api={required_status:pv.status,required_subject_commit:task.source_commit,
    target_selector:"generic_donor",target_status:"PASS_SOURCE_API_UNCOMPILED",
    actual_review:desc("compile_source/independent_source_API_review.json"),
    required_fields:pick(pv,["schema","status","mathematical_status","generic_donor","actual_calls","P196"]),
    aggregate_review_scope:"The immutable aggregate review also covers the later focused module. Only its exact generic_donor selector supplies this stage-1 source/API gate."};
  contracts.Root_source_api={accepted_commit:task.root_API_commit,actual_review:desc("reference/current_Root_source_API_review.json"),
    required_fields:pick(rv,["schema","status","module","namespace","source","source_commit","source_status","independent_review_commit","independent_review","independent_readback_commit","compile_prerequisites","public_endpoints","public_statement_evidence","accepted_dependencies","target_closure","actual","compiler_calls","kernel_calls","full_kernel_acceptance","execution_authorized","P196"])};
  contracts.source_inventory=desc("reference/accepted_source_inventory.json");
  put("acceptance_contracts.json",contracts);
  const binding=names(get("dependency_binding.json"));
  Object.assign(binding,{source_commit:task.source_commit,module:task.module,source_sha256:task.source.sha256,source_bytes:task.source.bytes,
    source_api_review:desc("compile_source/independent_source_API_review.json"),
    source_api_target_selector:"generic_donor",
    original_source_inventory_sha256:O["reference/accepted_source_inventory.json"].pin.sha256,
    runtime_inventory_sha256:O["compile_source/harness/import_inventory.json"].pin.sha256,
    Root_source_api_review:desc("reference/current_Root_source_API_review.json"),Root_source_API_commit:task.root_API_commit});
  put("dependency_binding.json",binding);
  const shape=names(get("expected_official_protection_shape.json"));
  Object.assign(shape,{module:task.module,original_fixed_files:clone(execution.protected_files),original_fixed_paths:clone(execution.protected_files)});
  put("expected_official_protection_shape.json",shape);
  const inventoryFiles=Object.entries(originalFiles).map(([path,f])=>({path,mode:"100644",...f.pin})).sort((a,b)=>a.path.localeCompare(b.path));
  put("history/parent_source_inventory.json",{schema:"p196.persistent_register.exact_source_parent_inventory.v1",
    commit:task.source_commit,prefix:task.source_prefix,files:inventoryFiles,
    source_directory_snapshot:directory.pin,subdirectories_retained_without_execution:directory.value.filter(x=>x.type==="dir").map(x=>({path:x.name,git_tree:x.sha})),
    consumption:"Exactly the five top-level files are byte-verified and copied as custody. Only PersistentPrefixRegister0001.lean is compiled; constructor and historical result bodies are never invoked or evaluated."});
  for(const [p,f]of Object.entries(originalFiles))alias("prepared_source/"+p,f);
  put("inputs/canonical_parent_source_directory.json",directory.raw);
  put("inputs/first_compile_prerequisites.json",prerequisites.raw);
  put("metadata/first_attempt_budget.json",{schema:"p196.persistent_register.first_attempt_budget.v1",status:"SOURCE_ONLY_UNMEASURED_BOUNDED_FIRST_ATTEMPT",
    source:task.source,retained_workload:{register_codes:381,label_values:19,prospective_stable_view_cases:381,
      prospective_next_view_cases:7239,ordered_public_endpoints:5,finite_checks_executed:0},
    first_compile_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_audit_timeout_seconds:60,
    scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:240,official_child_outer_timeout_seconds:300,
    address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
    source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,
    rationale:"The unchanged 7372-byte source contains structural prefix-register proofs and two finite by-decide instance fields. No timing or finite proof has been measured or replayed. This first attempt is bounded at 120 seconds for compile, 120 for same-object kernel and 60 for one fresh five-endpoint audit. Timeout or excessive evidence size blocks acceptance.",
    profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null});
  put("metadata/source_API_selector_binding.json",{schema:"p196.persistent_register.actual_source_API_selectors.v1",
    independent_review:{commit:task.independent_API_commit,record:peer.pin,selector:"generic_donor"},
    Root_source_API:{commit:task.root_API_commit,record:root.pin},
    generic_source:task.source,generic_source_commit:task.source_commit,
    top_level_focused_source_is_not_stage1_subject:true,
    previous_source_comparisons_adopted:632,previous_static_observations_adopted:18,previous_checks_replayed:0,
    stage2_waits_for_actual_stage1_FULL:true,source_only:true});
  return {files:O,config:C,counts:{restores:req.required_paths,contents:req.distinct_payloads,checkout:index.entry_count,
    checkout_bytes:index.total_payload_bytes,checkout_max:index.maximum_payload_bytes,checkout_tree:index.git_tree},
    source_inventory:inventoryFiles,task,derivations:{},construction_checks:[]};
}