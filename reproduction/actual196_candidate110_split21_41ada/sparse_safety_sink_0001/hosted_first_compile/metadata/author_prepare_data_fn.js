function prepareSinkData(K) {
  const H=eval(load("rootHashModuleCode")+";({describe,utf8Bytes,sha1Bytes})");
  const C=load(K+"_configuration"), D=load(K+"_json:donor/metadata/preparation_configuration.json");
  const F=load("Concrete196_gap_map_C479_0001_json:Sparse_Root_FULL.json"), R=load(K+"_json:Root_source_API.json"), P=load(K+"_json:peer_source_API_review.json");
  const J=n=>JSON.parse(load(K+"_raw:donor/"+n));
  const copy=x=>JSON.parse(JSON.stringify(x));
  const runtime=x=>JSON.parse(JSON.stringify(x).split(D.root).join(C.root).split(D.output).join(C.output));
  const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const texts={},pins={},json={},aliases={};
  function put(path,value){const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n";texts[path]=raw;pins[path]=H.describe(raw);if(typeof value!=="string")json[path]=value;return pins[path];}
  function alias(path,desc){aliases[path]={path,mode:"100644",...pin(desc)};pins[path]=pin(desc);}
  const manifest=load(K+"_json:donor_source_manifest.json");
  const oldrow=n=>manifest.files.find(x=>x.path===n);
  for(const path of ["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py","reference/Root_partial_import_adoption.json","reference/Root_target_byte_adoption.json","reference/current_actual196_context_FULL.json"])alias(path,oldrow(path));
  alias("reference/accepted_sparse_FULL.json",C.sparse_FULL);
  alias("reference/accepted_operations_donor_Root.json",{bytes:174661,git_blob:"ce89af010af2c3bde4916e1ad27476652191cd58",sha256:"db6d959d21ddd64d57549ca742f8bc7180895ca26a9879d74a9bcd1955bc021c"});
  alias("reference/accepted_operations_donor_peer.json",{bytes:18369,git_blob:"09838919c2bbe43d160ead483852f0cd2ccb3dfd",sha256:"2424484962efa5bf040a609d49ee7f1d38151b1ee73065ddc90a9afce8a5a27a"});
  alias("reference/accepted_decoder_donor_peer.json",{bytes:15683,git_blob:"f7f9c7a84d1c32f0320c45682db4ea8ae913bdd7",sha256:"be943bd16d48043b1961092eaec9b590512182e09ff6a1d637f93d9bdfd7c7f0"});
  alias("reference/Root_source_API_review.json",C.Root_source_API);
  alias("reference/independent_source_API_review.json",C.peer_source_API);
  alias("reference/source_API_consumer.json",load(K+"_pin:peer_source_API_consumer.json"));
  alias("reference/source_API.json",load(K+"_pin:source_API.json"));
  alias("reference/accepted_imports.json",load(K+"_pin:accepted_imports.json"));
  alias("source/"+C.name+".lean",C.source);
  const requirements=runtime(J("requirements.json"));
  requirements.schema="p196.sparse_safety_sink0001.first_compile.restoration_requirements.v1";
  requirements.status="BOUND_EXACT_ACCEPTED_SPARSE_SAFETY_SINK_IMPORTS";
  requirements.accepted_dependencies=requirements.context_modules=requirements.required_dependencies=23;
  requirements.target_reachable_closure=requirements.target_closure=24;
  requirements.source_api_review_pending=false;
  requirements.accepted_sparse_FULL=C.sparse_FULL;
  const sparse=load(K+"_json:accepted_imports.json").modules.find(m=>m.module==="P196.FoldedDFAMonitor.SparseCertificate0001");
  for(const [kind,ext]of [["source",".lean"],["object",".olean"]]){
    const d=sparse[kind],path=C.project+"/"+sparse.module.split(".").join("/")+ext;
    requirements.destinations.push({path,bytes:d.bytes,sha256:d.sha256,content_key:d.sha256});
    requirements.contents[d.sha256]={kind:"git_blob",repository:C.repository,blob:d.git_blob,authority_commit:C.sparse_FULL.commit,bytes:d.bytes,sha256:d.sha256};
  }
  requirements.required_paths=requirements.destinations.length;
  requirements.distinct_payloads=Object.keys(requirements.contents).length;
  requirements.required_bytes=requirements.destinations.reduce((s,r)=>s+r.bytes,0);
  requirements.unique_bytes=Object.values(requirements.contents).reduce((s,r)=>s+r.bytes,0);
  put("requirements.json",requirements);
  const inventory=runtime(J("import_inventory.json"));
  inventory.schema="p196.sparse_safety_sink0001.first_compile.import_inventory.v1";
  inventory.status="EXACT23_FULL_ACCEPTED_IMPORT_BYTE_DESCRIPTORS";
  inventory.target_module=C.module;inventory.source=C.source;inventory.source_API=C.Root_source_API;
  inventory.accepted_dependency_modules=inventory.required_dependency_modules=23;inventory.target_closure_modules=24;
  inventory.modules.push({module:sparse.module,source:pin(sparse.source),object:pin(sparse.object),source_path:C.project+"/"+sparse.module.split(".").join("/")+".lean",object_path:C.project+"/"+sparse.module.split(".").join("/")+".olean",imports:sparse.imports,restoration:{kind:"git_blob",repository:C.repository,blob:sparse.object.git_blob,authority_commit:C.sparse_FULL.commit,bytes:sparse.object.bytes,sha256:sparse.object.sha256},FULL:C.sparse_FULL,acceptance_state:"FULL_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT_ACCEPTED",target_reachable:true});
  inventory.accepted_sparse_FULL=C.sparse_FULL;
  put("import_inventory.json",inventory);
  const imports=runtime(J("compile_inputs/imports.json"));
  imports.schema="p196.sparse_safety_sink0001.frozen_import_bytes.v1";
  imports.required_dependency_modules=imports.current_accepted_dependency_modules=23;imports.target_closure_modules=24;
  const newRows=requirements.destinations.slice(-2).map(({path,bytes,sha256})=>({path,bytes,sha256}));
  imports.protected_files.push(...newRows);put("compile_inputs/imports.json",imports);
  const execution=runtime(J("compile_inputs/execution_inputs.json"));
  execution.schema="p196.sparse_safety_sink0001.first_compile.execution_inputs.v1";
  execution.dependency_count=23;execution.complete_closure_count=24;execution.target_module=C.module;execution.source_sha256=C.source.sha256;execution.source_bytes=C.source.bytes;
  execution.protected_files.push(...newRows);put("compile_inputs/execution_inputs.json",execution);
  const entries=J("checkout_payload_index.json").entries;
  entries.push(...["source","object"].map(kind=>({sha256:sparse[kind].sha256,git_blob:sparse[kind].git_blob,bytes:sparse[kind].bytes})));
  entries.sort((a,b)=>a.sha256.localeCompare(b.sha256));
  let treeBytes=[];
  for(const e of entries){treeBytes.push(...H.utf8Bytes("100644 "+e.sha256+"\0"));for(let i=0;i<40;i+=2)treeBytes.push(parseInt(e.git_blob.slice(i,i+2),16));alias("checkout_payloads/"+e.sha256,e);}
  const tree=H.sha1Bytes([...H.utf8Bytes("tree "+treeBytes.length+"\0"),...treeBytes]);
  const checkout={...J("checkout_payload_index.json"),schema:"p196.sparse_safety_sink0001.first_compile.checkout_payload_index.v1",git_tree:tree,origin_requirements:pins["requirements.json"],entries,entry_count:entries.length,total_payload_bytes:entries.reduce((s,e)=>s+e.bytes,0),maximum_payload_bytes:Math.max(...entries.map(e=>e.bytes))};
  put("checkout_payload_index.json",checkout);
  const sourceBinding={schema:"p196.sparse_safety_sink0001.first_compile.source_API_binding.v1",source:C.source,Root_source_API:C.Root_source_API,independent_source_API:C.peer_source_API,
   required_fields:{schema:R.schema,status:R.status,Root_SOURCE_API_accepted:true,module:C.module,source:C.source,source_subject:R.source_subject,source_API:R.source_API,accepted_imports:R.accepted_imports,accepted_dependency_count:23,total_project_closure:24,ordered_endpoints:C.endpoints,source_only:true,compiled:false,FULL_accepted:false,object:null,actual_axioms:null,actual_calls:0,execution_authorized:false,activation_authorized:false,concrete_certificate_supplied:false,P196:"UNRESOLVED"},
   required_independent_fields:{...load(K+"_json:peer_source_API_consumer.json").required_fields,schema:P.schema,status:P.status,source_API_accepted:true,source_changed:false,unresolved_findings:[]},
   current_accepted_imports:23,current_pending_imports:0,total_closure:24,ordered_endpoints:C.endpoints,accepted_checks_adopted:{peer:144,Root:60},accepted_observations_adopted:16,proof_checks_repeated:0,source_unchanged:true};
  put("source_API_binding.json",sourceBinding);
  const sparseRequired={};
  for(const name of ["target_module","target_source_bytes","target_source_sha256","target_source_git_blob","target_object_bytes","target_object_sha256","target_object_git_blob","accepted_imports","target_closure_modules","pending_full_dependency_modules","context_pairs","current_actual196_context_FULL_commit","current_actual196_context_FULL_sha256","compiler_returncode","same_object_kernel_returncode","fresh_axiom_audit_returncode","ordered_endpoints","old_import_source_compilations","old_import_kernel_replays","Root_FULL_accepted","FULL_accepted"])sparseRequired[name]=copy(F.downstream_sparse_fields[name]);
  C.sparse_FULL.required_field_bindings=Object.fromEntries(Object.keys(sparseRequired).map(k=>[k,"/downstream_sparse_fields/"+k]));
  const gate=J("dependency_gate.json");
  gate.schema="p196.sparse_safety_sink0001.first_compile.current_context_gate.v1";
  gate.status="BOUND_GENUINE_ACTUAL196_CONTEXT_AND_SPARSE_FULL";
  gate.required_source=C.source;gate.required_module=C.module;gate.required_import_count=23;gate.required_closure_count=24;
  gate.current_sparse_FULL=C.sparse_FULL;gate.required_sparse_fields=sparseRequired;
  gate.accepted_source_API=C.Root_source_API;gate.independent_source_API=C.peer_source_API;
  put("dependency_gate.json",gate);
  const ep={schema:"p196.sparse_safety_sink0001.first_compile_endpoint_plan.v1",module:C.module,namespace:C.namespace,source:C.source,direct_imports:C.direct_imports,endpoint_count:2,endpoints:C.endpoints.map((qualified_name,index)=>({index,qualified_name,kind:"theorem",fresh_imported_audit_required:true,expected_exact_axiom_set:null})),axioms_policy:J("endpoint_plan.json").axioms_policy,accepted_source_API:C.Root_source_API,independent_source_API:C.peer_source_API,source_proof_status:"UNCOMPILED",invariant_or_labeling_witness_supplied:false,successful_sparse_check_claimed:false,P196:"UNRESOLVED"};
  put("endpoint_plan.json",ep);
  const counts={accepted_imports:23,required_imports:23,total_closure:24,endpoints:2,restored_paths:requirements.required_paths,restored_bodies:requirements.distinct_payloads,source_object_import_paths:imports.protected_files.length,compiler_protected_paths:execution.protected_files.length+1,official_base_protected_paths:requirements.required_paths+2,checkout_payloads:entries.length,checkout_payload_bytes:checkout.total_payload_bytes,checkout_payload_maximum_bytes:checkout.maximum_payload_bytes};
  const boundary={schema:"p196.sparse_safety_sink0001.first_compile.source_only_boundary.v1",status:"INERT_SOURCE_CONTROLS_WITH_GENUINE_DEPENDENCY_FULL_NEW_TARGET_UNCOMPILED",source:C.source,source_API:C.Root_source_API,independent_source_API:C.peer_source_API,counts,programs_are_unexecuted_source:true,actual_dependency_admission_pending:false,program_parse_pass_claimed:false,current_calls:{source_compile:0,kernel:0,axiom_audit:0,restoration:0,original:0,observer:0,decoder:0,archive:0,branch_or_ref:0},planned_calls_after_final_review:{new_source_compile:1,same_new_object_kernel:1,fresh_imported_axiom_audit:1,ordered_endpoint_prints:2,old_import_compiles:0,old_import_kernel_replays:0},source_has_no_concrete_DFA_labels_or_supports:true,successful_sparse_check_claimed:false,P196:"UNRESOLVED",current_context_FULL:C.current_actual196_context_FULL,current_sparse_FULL:C.sparse_FULL,old_sparse_scope:{candidate:"fc79bb638c7ee2d95b049e63da3b6a4feced6729",run_id:52308608583,job_id:161773203735,original:1,observer:1,decoder:1,archive:0,permanently_closed:true},old_scope_reentry:false};
  put("source_only_boundary.json",boundary);
  return{configuration:C,texts,pins,json,aliases,counts,sparse_required_fields:sparseRequired};
}
