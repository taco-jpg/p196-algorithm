function bindMixedCurrentFullInputs(S,D,H,helpersSource,Q) {
  const U=eval("("+helpersSource+")")(S,D,H),C=S.constants,clone=U.clone,clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  U.need(!S.completed_stages.includes("G_CURRENT_GENUINE_FULL_INPUTS_AND_EXACT_RESTORATION"),"New current FULL binding only");
  U.need(S.pending_full.actual_FULL===null&&S.preparation_complete===false,"Historical pending state retained until genuine FULL");
  const got=H.pin(Q.raw),full=JSON.parse(Q.raw),dir=JSON.parse(Q.directory_raw),commit=JSON.parse(Q.commit_raw);
  U.check("new_genuine_Seeded_Root_FULL_publication_binding",JSON.stringify(clean(got))===JSON.stringify(clean(Q.locator.pin))&&
    commit.sha===Q.locator.commit&&commit.tree.sha===Q.locator.tree&&JSON.stringify(commit.parents.map(x=>x.sha))===JSON.stringify([Q.locator.parent])&&
    dir.some(x=>x.name==="root_full_acceptance.json"&&x.sha===got.git_blob&&x.size===got.bytes&&x.type==="file")&&
    full.root_full_acceptance===true&&full.full_kernel_acceptance===true&&full.module===S.direct[0]&&
    full.source_preparation_commit===S.pending_full.source_commit&&full.source_sha256===S.pending_full.source.sha256&&
    full.source.bytes===S.pending_full.source.bytes&&full.source.git_blob===S.pending_full.source.git_blob&&
    full.object.bytes===132912&&full.object.sha256==="07c9f33682c3ad37f3e99d913677f1f8c5866161f9d95e19b3a6c69e15fe2d26"&&
    full.object.git_blob==="b5e739155d9f77e4d0353ac473d5f9007f773880"&&
    full.compile_actual.run_id===52051090231&&full.compile_actual.job_id===160942058639&&full.compile_actual.conclusion==="failure"&&
    full.compile.status==="COMPILER_SUCCESS"&&full.compile.returncode===0&&
    full.official_actual.run_id===52058856385&&full.official_actual.job_id===160966941238&&full.official_actual.conclusion==="success"&&
    full.official_kernel.returncode===0&&full.imported_axiom_audit.returncode===0&&full.new_target_compilations===0&&
    full.historical_target_compilations===1&&full.original_and_decoder_permanently_closed===true,
    {record:got,commit:Q.locator.commit,compile_actual:full.compile_actual,official_actual:full.official_actual,
     scope:"New FULL metadata binding only; prior actual and source comparisons adopted without replay."});
  U.json("history/mixed_seeded_preparation/unmaterialized_pending_stage_G.json",{
    schema:"p196-unmaterialized-draft-observation-v1",summary_referred_to_pending_source:true,
    actual_retained_source_present:false,actual_invocation_present:false,publication_present:false,
    old_source_reconstructed:false,decision:"Superseded by a separately authored genuine-FULL-bound data constructor.",
    new_subject_calls:0,proof_calls:0});
  U.put("reference/native_seeded_full_acceptance.json",Q.raw);
  U.put("metadata/mixed_seeded_constructor/Seeded_FULL_commit_metadata.raw.json",Q.commit_raw);
  U.put("metadata/mixed_seeded_constructor/Seeded_FULL_directory_metadata.raw.json",Q.directory_raw);
  const descriptor={path:"reference/native_seeded_full_acceptance.json",module:full.module,commit:Q.locator.commit,
    ...clean(got),genuine_full:true,plan_sha_field:"seeded_full_acceptance_sha256",
    module_identity:{source_sha256:full.source.sha256,source_bytes:full.source.bytes,source_git_blob:full.source.git_blob,
      object_sha256:full.object.sha256,object_bytes:full.object.bytes,object_git_blob:full.object.git_blob},
    direct_p196_imports:clone(S.pending_full.direct_p196_imports),
    required_fields:Object.entries(full).map(([k,v])=>({field:[k],value:clone(v)})),
    tuple_scope:"Compile tuple has provider failure after successful compiler; distinct official tuple has kernel/audit success. Both original intakes are permanently closed."};
  const sample={...clone(S.available_direct_FULL),plan_sha_field:"sample_unit_full_acceptance_sha256"};
  S.direct_FULLs=[descriptor,sample];
  const pendingHistory=clone(S.pending_full);
  U.json("history/mixed_seeded_preparation/last_pending_Seeded_dependency.json",pendingHistory);
  const oldInventory=JSON.parse(D.bodies[D.mapping["compile_source/harness/import_inventory.json"].git_blob]);
  const oldReq=JSON.parse(D.bodies[D.mapping["requirements.json"].git_blob]);
  const oldIndex=JSON.parse(D.bodies[D.mapping["checkout_payload_index.json"].git_blob]);
  const physical=(m,extension)=>"anchored_successor_normalization/native/lean/"+m.replaceAll(".","/")+extension;
  const makeRow=d=>({module:d.module,direct_p196_imports:clone(d.direct_p196_imports),source:physical(d.module,".lean"),object:physical(d.module,".olean"),
    ...clone(d.module_identity),full_acceptance_commit:d.commit,full_acceptance:clean(d),full_kernel_acceptance:true,source_recompile:false,object_recompiled:false,old_proof_replay:false});
  const rows=[...clone(oldInventory.modules),...S.direct_FULLs.map(makeRow)];
  const byName=new Map(rows.map(x=>[x.module,x]));
  U.check("new_final_Mixed_42_import_inventory_closure",rows.length===42&&byName.size===42&&
    oldInventory.modules.every((r,i)=>JSON.stringify(rows[i])===JSON.stringify(r))&&
    rows.every(r=>r.direct_p196_imports.every(n=>byName.has(n)))&&S.direct.every(n=>byName.has(n))&&
    rows.every(r=>r.source===physical(r.module,".lean")&&r.object===physical(r.module,".olean")),
    {unchanged_inherited_rows:40,new_genuine_FULL_modules:S.direct,complete_target_closure:43});
  S.modules=rows;
  const inventory={...clone(oldInventory),schema:"p196-native-seeded-learner-trace-source-import-inventory-v1",
    status:"ALL_42_P196_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED",module:C.module,direct_p196_imports:clone(S.direct),
    direct_standard_imports:[],accepted_dependency_modules:42,required_dependency_modules:42,pending_full_dependency_modules:0,
    prospective_total_module_closure:43,modules:rows,
    inherited_inventory:{source_commit:C.donor_commit,...clean(D.mapping["compile_source/harness/import_inventory.json"])},
    historical_source_freeze_inventory:clean(S.prospective_inventory_pin),
    direct_current_FULL:S.direct_FULLs.map(d=>({module:d.module,commit:d.commit,path:d.path,...clean(d)})),
    source_only:true,execution_authorized:false,old_import_compiles:0,old_import_replays:0,
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_official_receipt:null};
  inventory.historical_donor_accepted_union_locator_receipt=inventory.accepted_union_locator_receipt;delete inventory.accepted_union_locator_receipt;
  S.inventory_pin=U.json("compile_source/harness/import_inventory.json",inventory);
  const protectedImports=rows.flatMap(r=>["source","object"].map(k=>({path:C.root+"/"+r[k],sha256:r[k+"_sha256"],bytes:r[k+"_bytes"]}))).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  U.check("new_Mixed_84_physical_import_paths",protectedImports.length===84&&new Set(protectedImports.map(x=>x.path)).size===84,
    {inventory:S.inventory_pin,direct_imports:S.direct,physical_source_object_paths:84});
  S.accepted_imports_pin=U.json("accepted_imports.json",{
    schema:"p196-native-seeded-learner-trace-accepted-imports-v1",status:"FROZEN_42_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",
    accepted_dependency_modules:42,required_dependency_modules:42,pending_full_dependency_modules:0,target_closure_modules:43,
    protected_files:protectedImports,direct_full_acceptances:S.direct_FULLs.map(d=>({module:d.module,commit:d.commit,path:d.path,...clean(d)})),
    source_only:true,execution_authorized:false,old_import_compiles:0,old_proof_replays:0});
  U.alias("reference/imports/NativeSeededEdgeTrace.lean.txt",full.source);
  U.alias("reference/imports/NativeSeededEdgeTrace.olean",full.object);
  U.alias("reference/imports/NativeSampleUnitContinuation.lean.txt",{bytes:sample.module_identity.source_bytes,sha256:sample.module_identity.source_sha256,git_blob:sample.module_identity.source_git_blob});
  U.alias("reference/imports/NativeSampleUnitContinuation.olean",{bytes:sample.module_identity.object_bytes,sha256:sample.module_identity.object_sha256,git_blob:sample.module_identity.object_git_blob});
  const runtime=C.root+"/"+C.runtime;
  const additionSpecs=[
    [C.root+"/"+physical(S.direct[0],".lean"),"reference/imports/NativeSeededEdgeTrace.lean.txt",Q.locator.commit],
    [C.root+"/"+physical(S.direct[0],".olean"),"reference/imports/NativeSeededEdgeTrace.olean",Q.locator.commit],
    [C.root+"/"+physical(S.direct[1],".lean"),"reference/imports/NativeSampleUnitContinuation.lean.txt",sample.commit],
    [C.root+"/"+physical(S.direct[1],".olean"),"reference/imports/NativeSampleUnitContinuation.olean",sample.commit],
    [runtime+"/accepted_dependencies/seeded_full_acceptance.json",descriptor.path,descriptor.commit],
    [runtime+"/accepted_dependencies/sample_unit_full_acceptance.json",sample.path,sample.commit],
    [runtime+"/accepted_dependencies/import_inventory.json","compile_source/harness/import_inventory.json",null],
    [runtime+"/accepted_dependencies/endpoint_plan.json","compile_source/harness/endpoint_plan.json",null],
    [runtime+"/accepted_dependencies/Root_source_API_adoption.json","reference/current_source_Root_API_adoption.json",C.Root_API_commit],
    [runtime+"/accepted_imports.json","accepted_imports.json",null],
    [runtime+"/reviewed_input/NativeSeededLearnerTrace.lean.txt","compile_source/NativeSeededLearnerTrace.lean.txt",C.source_commit],
    [runtime+"/source_api_review.json","compile_source/independent_source_API_review.json",C.source_API_commit]
  ];
  const req=clone(oldReq),additions=[];
  for(const [destination,path,commitPin]of additionSpecs){
    const p=S.mapping[path];U.need(!!p,"Exact new restoration source "+path);
    const row={path:destination,sha256:p.sha256,bytes:p.bytes,content_key:p.sha256};
    const reused=Object.prototype.hasOwnProperty.call(req.contents,p.sha256);
    if(!reused){req.contents[p.sha256]={kind:"git_blob",repository:C.repository,blob:p.git_blob,sha256:p.sha256,bytes:p.bytes,
      origin:"EXACT_CURRENT_ACCEPTED_OR_NEW_OWNED_METADATA",package_path:path,...(commitPin?{commit:commitPin}:{})};}
    req.destinations.push(row);
    additions.push({destination,row,content:clone(req.contents[p.sha256]),package_path:path,inherited_content_locator_reused:reused});
  }
  req.destinations.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  Object.assign(req,{schema:"p196-native-seeded-learner-trace-restoration-requirements-v1",compile_preparation_commit:C.source_commit,
    accepted_dependencies:42,required_dependencies:42,pending_full_dependencies:0,target_closure:43,
    required_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,
    required_bytes:req.destinations.reduce((a,r)=>a+r.bytes,0),unique_bytes:Object.values(req.contents).reduce((a,r)=>a+r.bytes,0),
    new_runtime_destination:runtime+"/hosted_runtime",source_api_review_pending:false,direct_full_acceptance_pending:false,
    source_only:true,execution_authorized:false,source_api_review_sha256:S.api_pin.sha256,
    source_Root_API_adoption_sha256:S.Root_API_pin.sha256,seeded_full_acceptance_sha256:descriptor.sha256,
    sample_unit_full_acceptance_sha256:sample.sha256,current_source_repair:"MIXED_THREE_QUALIFIED_CLOSED_BINDERS",
    inherited_seeded_repair1_requirements:{commit:C.donor_commit,...clean(D.mapping["requirements.json"])},
    all_original_123_destinations_and_120_payload_locators_unchanged:true});
  req.historical_donor_direct_FULL_fields={constructor_full_acceptance_sha256:req.constructor_full_acceptance_sha256,
    finite_trace_full_acceptance_sha256:req.finite_trace_full_acceptance_sha256};
  delete req.constructor_full_acceptance_sha256;delete req.finite_trace_full_acceptance_sha256;
  const newByPath=new Map(req.destinations.map(r=>[r.path,r]));
  U.check("new_Mixed_restoration_preserves_all_donor_rows_and_adds_exact12",
    additions.length===12&&req.destinations.length===135&&newByPath.size===135&&
    oldReq.destinations.every(r=>JSON.stringify(newByPath.get(r.path))===JSON.stringify(r))&&
    Object.entries(oldReq.contents).every(([k,v])=>JSON.stringify(req.contents[k])===JSON.stringify(v))&&
    additions.every(a=>!oldReq.destinations.some(r=>r.path===a.destination))&&
    protectedImports.every(p=>{const r=newByPath.get(p.path);return r&&r.sha256===p.sha256&&r.bytes===p.bytes;}),
    {old_paths:123,old_contents:120,new_paths:12,current_paths:135,current_contents:req.distinct_payloads});
  S.requirements_pin=U.json("requirements.json",req);
  S.restoration_additions_pin=U.json("restoration_additions.json",{schema:"p196-native-seeded-learner-trace-explicit-restoration-additions-v1",
    inherited_requirements:{commit:C.donor_commit,...clean(D.mapping["requirements.json"])},old_required_paths:123,old_distinct_payloads:120,
    additions,new_required_paths:req.required_paths,new_distinct_payloads:req.distinct_payloads,source_only:true,actual_restoration_calls:0,old_proof_replays:0,
    current_source_repair:"MIXED_THREE_QUALIFIED_CLOSED_BINDERS",current_genuine_direct_FULL:S.direct_FULLs.map(d=>({module:d.module,commit:d.commit,...clean(d)}))});
  const execution=clone(JSON.parse(D.bodies[D.mapping["compile_source/harness/execution_inputs.json"].git_blob]));
  Object.assign(execution,{schema:"p196-native-seeded-learner-trace-execution-inputs-v1",module:C.module,source_sha256:S.source_pin.sha256,
    source_bytes:S.source_pin.bytes,dependency_count:42,complete_closure_count:43,
    protected_files:req.destinations.map(r=>({path:r.path,sha256:r.sha256,bytes:r.bytes})),
    inherited_protected_path_count:123,inherited_requirements_sha256:D.mapping["requirements.json"].sha256});
  S.execution_inputs_pin=U.json("compile_source/harness/execution_inputs.json",execution);
  const bySHA=new Map();
  for(const c of Object.values(req.contents)){
    const x=c.kind==="git_blob"?c:c.carrier;
    if(x){U.need(x.kind==="git_blob"&&x.repository===C.repository,"Current immutable checkout source");
      const row={bytes:x.bytes,git_blob:x.blob,sha256:x.sha256},previous=bySHA.get(x.sha256);
      U.need(!previous||JSON.stringify(previous)===JSON.stringify(row),"Consistent shared checkout identity");bySHA.set(x.sha256,row);}
  }
  const entries=[...bySHA.values()].sort((a,b)=>a.sha256.localeCompare(b.sha256)),tree=U.treePin(entries);
  U.check("new_Mixed_checkout_union_preserves90_and_counts_exactly",
    oldIndex.entries.every(r=>JSON.stringify(bySHA.get(r.sha256))===JSON.stringify(r))&&
    new Set(entries.map(x=>x.sha256)).size===entries.length,
    {inherited_checkout_entries:90,new_checkout_entries:entries.length-90,checkout_entries:entries.length,
     total_bytes:entries.reduce((a,r)=>a+r.bytes,0),maximum_bytes:Math.max(...entries.map(r=>r.bytes)),computed_tree:tree});
  const index={schema:"p196-native-seeded-learner-trace-checkout-payload-index-v1",repository:C.repository,relative_directory:"checkout_payloads",
    entry_count:entries.length,git_tree:tree,entries,total_payload_bytes:entries.reduce((a,r)=>a+r.bytes,0),
    maximum_payload_bytes:Math.max(...entries.map(r=>r.bytes)),origin_requirements:{path:"requirements.json",...clean(S.requirements_pin)},
    inherited_checkout_entries:90,original_90_entries_unchanged:true,actual_network_payload_reads:0,actual_restoration_calls:0,
    direct_full_pending:false,current_repair:"MIXED_THREE_QUALIFIED_CLOSED_BINDERS",previous_index:clean(D.mapping["checkout_payload_index.json"])};
  S.checkout_index_pin=U.json("checkout_payload_index.json",index);
  for(const entry of entries)U.alias("checkout_payloads/"+entry.sha256,entry);
  const transport=clone(JSON.parse(D.bodies[D.mapping["checkout_transport_contract.json"].git_blob]));
  Object.assign(transport,{schema:"p196-native-seeded-learner-trace-immutable-checkout-transport-contract-v1",
    requirements_sha256:S.requirements_pin.sha256,index_sha256:S.checkout_index_pin.sha256,index_bytes:S.checkout_index_pin.bytes,
    git_tree:tree,payload_count:entries.length,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,
    inherited_paths:123,inherited_locators:120,inherited_checkout_records:90});
  S.checkout_transport_pin=U.json("checkout_transport_contract.json",transport);
  S.counts={imports:42,closure:43,protected_paths:req.required_paths,distinct_payloads:req.distinct_payloads,
    new_destinations:additions.length,compile_protections:req.required_paths+1,official_protections:null,
    checkout_payloads:entries.length,checkout_bytes:index.total_payload_bytes,checkout_maximum:index.maximum_payload_bytes};
  S.seeded_FULL=descriptor;S.available_direct_FULL=sample;
  S.pending_full={...pendingHistory,actual_object:clean(full.object),actual_FULL:{commit:Q.locator.commit,...clean(got)},status:"GENUINE_ROOT_FULL_ACCEPTED"};
  S.pending_module=null;S.genuine_full_imports=42;
  U.json("metadata/mixed_seeded_current_FULL_bindings.json",{schema:"p196-current-mixed-direct-FULL-bindings-v1",
    current_direct_FULL:S.direct_FULLs,source_freeze_preserved:clean(S.prospective_inventory_pin),
    original_compile_and_later_official_tuples_explicit:true,all_inherited_40_imports_unchanged:true,
    current_genuine_FULL_imports:42,current_pending_FULL_imports:0,prospective_target_closure:43,
    subject_calls:0,old_actual_checks_replayed:0,execution_authorized:false});
  S.completed_stages.push("G_CURRENT_GENUINE_FULL_INPUTS_AND_EXACT_RESTORATION");
  return S;
}