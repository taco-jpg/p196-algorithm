function(S,F,H,I,finiteFull,U) {
  const {clone,need,check,alias,json,treePin}=U;
  const C=S.constants;
  need(!S.completed_stages.includes("B_GENUINE_FULL_AND_EXACT_RESTORATION"),"Stage already completed");
  need(finiteFull&&finiteFull.raw&&finiteFull.pin&&finiteFull.data&&finiteFull.commit,"Actual independently adopted FiniteTrace FULL required");
  const full=finiteFull.data,finiteModule="P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement";
  check("new_genuine_FiniteTrace_FULL_dependency",
    full.module===finiteModule&&full.full_kernel_acceptance===true&&
    full.source_bytes===F.source_pin.bytes&&full.source_sha256===F.source_pin.sha256&&full.source_git_blob===F.source_pin.git_blob&&
    full.object_bytes===S.pending_FiniteTrace_actual.object.bytes&&full.object_sha256===S.pending_FiniteTrace_actual.object.sha256&&
    full.object_git_blob===S.pending_FiniteTrace_actual.object.git_blob&&full.accepted_imports===38&&
    (full.total_closure??full.closure)===39&&full.original_intake_closed===true&&
    full.original_log_requests===1&&full.decoder_invocations===1,
    {commit:finiteFull.commit,record:finiteFull.pin,module:full.module,object:{bytes:full.object_bytes,sha256:full.object_sha256,git_blob:full.object_git_blob}});
  S.FiniteTrace_FULL={commit:finiteFull.commit,prefix:finiteFull.prefix,...finiteFull.pin};
  S.bodies[finiteFull.pin.git_blob]=finiteFull.raw;
  S.known_git_blobs=[...new Set([...S.known_git_blobs,finiteFull.pin.git_blob,full.object_git_blob])];
  alias("reference/finite_trace_full_acceptance.json",finiteFull.pin);
  alias("reference/imports/NativeFiniteTraceLabelAgreement.olean",{bytes:full.object_bytes,sha256:full.object_sha256,git_blob:full.object_git_blob});
  const descriptor=(path,module,commit,pin,record,direct,planField)=>{
    const keys=["source_sha256","source_bytes","source_git_blob","object_sha256","object_bytes","object_git_blob"];
    const module_identity=Object.fromEntries(keys.map(k=>[k,record[k]]));
    const required_fields=Object.entries(record).filter(([k])=>!["checks","reviewer_metadata_history"].includes(k)).map(([k,v])=>({field:[k],value:clone(v)}));
    return {path,module,commit,bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob,genuine_full:true,
      plan_sha_field:planField,module_identity,direct_p196_imports:clone(direct),required_fields,
      historical_import_resources_preserved_exactly:true,current_new_target_limits_remain:
        {timeout_per_stage:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true}};
  };
  S.fulls=[
    descriptor("reference/constructor_full_acceptance.json",C.direct[0],C.constructor_FULL_commit,I.constructor_FULL.pin,
      I.constructor_FULL.data,S.constructor_row.direct_p196_imports,"constructor_full_acceptance_sha256"),
    descriptor("reference/finite_trace_full_acceptance.json",C.direct[1],finiteFull.commit,finiteFull.pin,
      full,F.direct,"finite_trace_full_acceptance_sha256")
  ];
  const imported=(d,base)=>({...clone(base??{}),module:d.module,direct_p196_imports:clone(d.direct_p196_imports),
    source:"anchored_successor_normalization/native/lean/"+d.module.replaceAll(".","/")+".lean",
    object:"anchored_successor_normalization/native/lean/"+d.module.replaceAll(".","/")+".olean",
    ...clone(d.module_identity),full_acceptance_commit:d.commit,
    full_acceptance:{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob},full_kernel_acceptance:true,
    source_recompile:false,object_recompiled:false,old_proof_replay:false});
  S.modules=[...clone(F.modules),imported(S.fulls[0],S.constructor_row),imported(S.fulls[1])];
  check("new_additive_union_preserves_38_donor_rows",
    S.modules.length===40&&new Set(S.modules.map(x=>x.module)).size===40&&
    JSON.stringify(S.modules.slice(0,38))===JSON.stringify(F.modules)&&
    S.modules.every(x=>x.module!==C.module),
    {inherited_exact:38,new_targets:S.fulls.map(x=>x.module),accepted_imports:40,target_closure:41,old_checks_replayed:0});
  const moduleNames=new Set(S.modules.map(x=>x.module));
  check("new_additive_import_graph_closed",
    S.modules.every(x=>x.direct_p196_imports.every(m=>moduleNames.has(m)))&&C.direct.every(m=>moduleNames.has(m)),
    {direct_imports:C.direct,constructor_direct_imports:S.constructor_row.direct_p196_imports,finite_trace_direct_imports:F.direct});
  const inv={schema:"p196-native-seeded-edge-trace-source-import-inventory-v1",
    status:"ALL_40_P196_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED",module:C.module,
    direct_p196_imports:clone(C.direct),direct_standard_imports:[],accepted_dependency_modules:40,
    required_dependency_modules:40,pending_full_dependency_modules:0,prospective_total_module_closure:41,
    modules:clone(S.modules),
    inherited_inventory:{source_commit:C.donor_commit,...F.inv_pin,modules_preserved_exactly:38},
    accepted_union_locator_receipt:{commit:C.union_commit,...I.dependency_union.pin,historical_pending_slot_resolved_by:S.FiniteTrace_FULL},
    source_only:true,execution_authorized:false,old_import_compiles:0,old_import_replays:0,
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_official_receipt:null};
  S.inventory_pin=json("compile_source/harness/import_inventory.json",inv);
  const protectedImports=S.modules.flatMap(row=>["source","object"].map(kind=>({path:C.root+"/"+row[kind],sha256:row[kind+"_sha256"],bytes:row[kind+"_bytes"]}))).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  const accepted={schema:"p196-native-seeded-edge-trace-accepted-imports-v1",
    status:"FROZEN_40_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",accepted_dependency_modules:40,required_dependency_modules:40,
    pending_full_dependency_modules:0,target_closure_modules:41,protected_files:protectedImports,
    direct_full_acceptances:S.fulls.map(d=>({module:d.module,commit:d.commit,path:d.path,bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob})),
    source_only:true,execution_authorized:false,old_import_compiles:0,old_proof_replays:0};
  S.accepted_pin=json("accepted_imports.json",accepted);
  const req=clone(F.requirements),basePaths=new Set(req.destinations.map(x=>x.path));
  S.additions=[];
  const add=(dest,path,pin,commit)=>{
    need(!basePaths.has(dest)&&!S.additions.some(x=>x.destination===dest),"Fresh restoration path");
    const row={path:dest,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256};
    let content=req.contents[pin.sha256],reused=!!content;
    if(content)need(content.bytes===pin.bytes,"Shared exact content bytes");
    else{
      content={kind:"git_blob",repository:C.repository,blob:pin.git_blob,sha256:pin.sha256,bytes:pin.bytes,
        origin:"EXACT_CURRENT_ACCEPTED_OR_NEW_OWNED_METADATA",package_path:path};
      if(commit)content.commit=commit;
      req.contents[pin.sha256]=content;
    }
    req.destinations.push(row);
    S.additions.push({destination:dest,row,content:clone(content),package_path:path,inherited_content_locator_reused:reused});
  };
  for(const d of S.fulls){
    const name=d.module.split(".").at(-1);
    for(const kind of ["source","object"]){
      const extension=kind==="source"?".lean":".olean",pp="reference/imports/"+name+extension+(kind==="source"?".txt":"");
      add(C.root+"/anchored_successor_normalization/native/lean/"+d.module.replaceAll(".","/")+extension,pp,
        {bytes:d.module_identity[kind+"_bytes"],sha256:d.module_identity[kind+"_sha256"],git_blob:d.module_identity[kind+"_git_blob"]},d.commit);
    }
  }
  const D=C.root+"/"+C.runtime;
  add(D+"/prepared_source/NativeSeededEdgeTrace.lean.txt","compile_source/NativeSeededEdgeTrace.lean.txt",S.source_pin,C.source_commit);
  add(D+"/source_api_review.json","compile_source/independent_source_API_review.json",S.api_pin,C.peer_commit);
  add(D+"/accepted_dependencies/Root_source_API_adoption.json","reference/current_Root_source_API_adoption.json",S.Root_API_pin,C.Root_API_commit);
  add(D+"/accepted_dependencies/import_inventory.json","compile_source/harness/import_inventory.json",S.inventory_pin);
  add(D+"/accepted_dependencies/endpoint_plan.json","compile_source/harness/endpoint_plan.json",S.endpoint_pin);
  for(const d of S.fulls)add(D+"/accepted_dependencies/"+d.path.split("/").at(-1),d.path,d,d.commit);
  add(D+"/accepted_imports.json","accepted_imports.json",S.accepted_pin);
  const historical={};
  for(const key of ["inherited_native_finite_label_requirements","all_original_94_destinations_and_93_payload_locators_unchanged"])
    if(key in req){historical[key]=req[key];delete req[key];}
  req.schema="p196-native-seeded-edge-trace-restoration-requirements-v1";
  req.status="BOUND_EXACT_ACCEPTED_IMPORTS";req.accepted_dependencies=40;req.required_dependencies=40;
  req.target_closure=41;req.pending_full_dependencies=0;req.source_api_review_pending=false;req.direct_full_acceptance_pending=false;
  req.compile_preparation_commit=C.source_commit;req.new_runtime_destination=D+"/hosted_runtime";
  req.destinations.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
  req.required_bytes=req.destinations.reduce((s,x)=>s+x.bytes,0);
  req.unique_bytes=Object.values(req.contents).reduce((s,x)=>s+x.bytes,0);
  req.inherited_native_finite_trace_requirements={commit:C.donor_commit,...F.req_pin};
  req.all_original_111_destinations_and_109_payload_locators_unchanged=true;
  req.historical_donor_fields=historical;
  req.constructor_full_acceptance_sha256=S.fulls[0].sha256;req.finite_trace_full_acceptance_sha256=S.fulls[1].sha256;
  S.requirements=req;S.requirements_pin=json("requirements.json",req);
  S.additions_pin=json("restoration_additions.json",{schema:"p196-native-seeded-edge-trace-explicit-restoration-additions-v1",
    inherited_requirements:{commit:C.donor_commit,...F.req_pin},old_required_paths:111,old_distinct_payloads:109,
    additions:S.additions,new_required_paths:req.required_paths,new_distinct_payloads:req.distinct_payloads,
    source_only:true,actual_restoration_calls:0,old_proof_replays:0});
  check("new_restoration_delta_preserves_111_paths_and_109_locators",
    F.requirements.destinations.every(r=>JSON.stringify(req.destinations.find(x=>x.path===r.path))===JSON.stringify(r))&&
    Object.entries(F.requirements.contents).every(([k,v])=>JSON.stringify(req.contents[k])===JSON.stringify(v))&&
    req.destinations.length===111+S.additions.length&&new Set(req.destinations.map(x=>x.path)).size===req.destinations.length,
    {inherited_paths:111,inherited_locators:109,new_paths:S.additions.length,current_paths:req.required_paths,current_locators:req.distinct_payloads});
  const bySha={};
  for(const content of Object.values(req.contents)){
    const p=content.kind==="git_blob"?content:content.carrier;
    if(!p)continue;
    need(p.kind==="git_blob"&&p.repository===C.repository,"Existing repository checkout locator");
    const row={bytes:p.bytes,git_blob:p.blob,sha256:p.sha256};
    need(!bySha[row.sha256]||JSON.stringify(bySha[row.sha256])===JSON.stringify(row),"Consistent checkout alias");bySha[row.sha256]=row;
  }
  S.entries=Object.values(bySha).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  const tree=treePin(S.entries);
  S.index={schema:"p196-native-seeded-edge-trace-checkout-payload-index-v1",repository:C.repository,
    relative_directory:"checkout_payloads",entry_count:S.entries.length,git_tree:tree,entries:S.entries,
    total_payload_bytes:S.entries.reduce((s,x)=>s+x.bytes,0),maximum_payload_bytes:Math.max(...S.entries.map(x=>x.bytes)),
    origin_requirements:{commit:null,...S.requirements_pin},inherited_checkout_entries:F.entries.length,
    original_79_entries_unchanged:true,actual_network_payload_reads:0,actual_restoration_calls:0,direct_full_pending:false};
  S.index_pin=json("checkout_payload_index.json",S.index);
  for(const row of S.entries)alias("checkout_payloads/"+row.sha256,row);
  check("new_checkout_delta_preserves_all_79_donor_entries",
    F.entries.every(x=>JSON.stringify(bySha[x.sha256])===JSON.stringify(x))&&S.entries.length===Object.keys(bySha).length,
    {inherited:79,current:S.entries.length,computed_git_tree:tree,total_bytes:S.index.total_payload_bytes,maximum_bytes:S.index.maximum_payload_bytes,actual_publication:false});
  S.counts={imports:40,closure:41,protected_paths:req.required_paths,distinct_payloads:req.distinct_payloads,
    new_destinations:S.additions.length,compile_protections:req.required_paths+1,official_protections:req.required_paths+23,
    checkout_payloads:S.entries.length,checkout_bytes:S.index.total_payload_bytes,checkout_maximum:S.index.maximum_payload_bytes};
  const execution={schema:"p196-native-seeded-edge-trace-execution-inputs-v1",status:"FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE",
    module:C.module,source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,dependency_count:40,
    complete_closure_count:41,protected_files:req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})),
    inherited_protected_path_count:111,inherited_requirements_sha256:F.req_pin.sha256,
    source_only:true,execution_authorized:false,old_import_compiles:0,old_proof_replays:0};
  S.execution_inputs=execution;S.inputs_pin=json("compile_source/harness/execution_inputs.json",execution);
  S.transport_pin=json("checkout_transport_contract.json",{schema:"p196-native-seeded-edge-trace-immutable-checkout-transport-contract-v1",
    status:"SOURCE_ONLY_EXACT_GIT_PAYLOADS_PENDING_INDEPENDENT_REVIEW",repository:C.repository,
    requirements_sha256:S.requirements_pin.sha256,index_sha256:S.index_pin.sha256,index_bytes:S.index_pin.bytes,
    git_tree:tree,relative_directory:"checkout_payloads",payload_count:S.entries.length,
    total_payload_bytes:S.index.total_payload_bytes,maximum_payload_bytes:S.index.maximum_payload_bytes,
    inherited_paths:111,inherited_locators:109,inherited_checkout_records:79,
    all_inherited_destinations_and_content_locators_unchanged:true,
    copy_policy:{regular_files_only:true,no_symlinks:true,exact_byte_count:true,sha256_required:true,bounded_reads:true,
      no_payload_api_fetch:true,no_network_fallback:true,no_retry:true},
    provider_identity_checks_unchanged:true,permissions_unchanged:{contents:"read",actions:"read"},
    source_only:true,execution_authorized:false,actual_restoration:null});
  S.completed_stages.push("B_GENUINE_FULL_AND_EXACT_RESTORATION");
  return {counts:S.counts,requirements:S.requirements_pin,index:S.index_pin,checkout_tree:tree,checks:S.checks.length};
}
