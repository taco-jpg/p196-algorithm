function validateFactoredRepair2Packet(raws, descriptors, H) {
  let checks = 0;
  const fieldReads = [];
  const need = (ok, label) => { checks++; if (!ok) throw new Error(label); };
  const canonical = x => x === null || typeof x !== "object" ? JSON.stringify(x) :
    Array.isArray(x) ? "[" + x.map(canonical).join(",") + "]" :
    "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + canonical(x[k])).join(",") + "}";
  const equal = (a,b,label) => need(canonical(a) === canonical(b), label);
  const read = p => { need(typeof raws[p] === "string", "Raw fixture exists: " + p); return raws[p]; };
  const json = p => JSON.parse(read(p));
  const pin = (p,sha,bytes) => {
    const raw=read(p), actual=H(raw); need(actual.sha256===sha,"Raw SHA: "+p);
    if(bytes!==undefined)need(actual.bytes===bytes,"Raw size: "+p);
    return actual;
  };
  const root="/workspace/scratch/41adaf5a294f";
  const oldHistory="history/accepted_resource_repair1_operations/";
  const module="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileFactoredNumericCorrespondence";
  const sourceSHA="8a68c9020335beccba253c29927026ca4cc023efb0f93c80780a3bb015fd07bf";
  const oldSourceSHA="790d0c3345cf8457927f75212d95ec0b9f987439120f47b1af7429a8c5dc6e49";
  const stage=root+"/profile_factored_numeric_correspondence/resource_repair2_compile";
  const packagePath="reproduction/actual196_profile_factored_numeric_correspondence_41ada/hosted_resource_repair2_compile";
  need(Object.keys(descriptors).length<600,"Bounded packet");
  for(const [p,d] of Object.entries(descriptors)) {
    need(p!==""&&!p.startsWith("/")&&!p.split("/").includes("..")&&!p.includes("\\"),"Canonical packet path: "+p);
    need(d.path===p&&/^[0-9a-f]{64}$/.test(d.sha256)&&Number.isInteger(d.bytes)&&d.bytes>0,"Descriptor: "+p);
    if(d.git_blob!==undefined)need(/^[0-9a-f]{40}$/.test(d.git_blob),"Git blob: "+p);
    if(raws[p]!==undefined && !["source_manifest.json","validation/metadata_result.json","validation/json_field_access_audit.json"].includes(p))pin(p,d.sha256,d.bytes);
  }
  const plan=json("plan.json"), request=json("review_request.json"), req=json("requirements.json");
  const inputs=json("compile_source/harness/execution_inputs.json"), inventory=json("compile_source/harness/import_inventory.json");
  const endpoint=json("compile_source/harness/endpoint_plan.json"), contract=json("compile_source/first_compile_contract.json");
  const oldReq=json(oldHistory+"requirements.json"), oldInputs=json(oldHistory+"compile_source/harness/execution_inputs.json");
  const oldInventory=json(oldHistory+"compile_source/harness/import_inventory.json");
  const src=read("compile_source/ProfileFactoredNumericCorrespondence.lean.txt");
  pin("compile_source/ProfileFactoredNumericCorrespondence.lean.txt",sourceSHA,22414);
  equal([plan.module,plan.module_count,plan.endpoint_count,plan.accepted_dependencies,plan.target_closure,plan.source_bytes,plan.repair_index],
    [module,1,4,87,88,22414,2],"Current scope");
  need(plan.source_sha256===sourceSHA&&plan.compile_preparation_commit==="fe5e1cc403ff9be66eab83b5e9c81eb3c647241f","Current exact source");
  need(plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144,"Unrelaxed limits");
  need(plan.package===packagePath&&plan.branch==="research/41ada-profile-factored-numeric-correspondence-resource-repair2-compile","Fresh package/branch");
  need(plan.original_failed_target_compilations===2&&plan.new_changed_source_compile_limit===1,"One new compile after two failures");
  for(const k of ["old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits","solver_calls","native_queries","old_source_reruns"])need(plan[k]===0,"Zero forbidden calls: "+k);
  for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"])need(plan[k]===null,"Unbound actual field: "+k);
  need(plan.full_kernel_acceptance===false&&plan.changed_source_resource_behavior_unobserved===true&&plan.progress_emission_observed===false,"No outcome claim");
  const programMap={
    harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",
    inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",
    compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",
    dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",
    requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",
    workflow_sha256:"workflow.yml.draft",source_api_review_sha256:"compile_source/independent_source_API_review.json",
    source_preparation_review_sha256:"compile_source/independent_source_API_review.json",
    parent_source_inventory_sha256:"history/parent_source_inventory.json",resource_repair_record_sha256:"reference/resource_repair_source_record.json",
    resource_repair_derivation_sha256:"reference/resource_repair_derivation.json"
  };
  for(const [key,p] of Object.entries(programMap)) {
    need(plan[key]===descriptors[p].sha256,"Plan named pin: "+key);pin(p,plan[key],descriptors[p].bytes);
  }
  equal(plan.compile_source_files.map(x=>x.path).sort(),["ProfileFactoredNumericCorrespondence.lean.txt","independent_source_API_review.json","first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json"].sort(),"Seven prepared source files");
  for(const d of plan.compile_source_files) {const p="compile_source/"+d.path;need(descriptors[p].sha256===d.sha256&&descriptors[p].bytes===d.bytes,"Compile source descriptor: "+p);}
  for(const [key,path] of Object.entries(programMap))if(key in contract)need(contract[key]===descriptors[path].sha256,"Contract named pin: "+key);
  need(contract.source_sha256===sourceSHA&&contract.source_bytes===22414&&contract.protected_paths===2374,"Source contract");
  equal([req.required_paths,req.distinct_payloads,plan.protected_paths,plan.distinct_payloads,plan.prospective_compile_protection_entries],[2374,1399,2374,1399,2375],"Exact restoration counts");
  need(req.destinations.length===2374&&Object.keys(req.contents).length===1399,"Restoration count/array consistency");
  const ds=new Map(req.destinations.map(x=>[x.path,x])), ids=new Map(inputs.protected_files.map(x=>[x.path,x]));
  need(ds.size===2374&&ids.size===2374&&inputs.protected_files.length===2374,"Unique protection paths");
  let requiredBytes=0;
  for(const [p,d] of ds) {
    need(p.startsWith(root+"/")&&!p.split("/").includes("..")&&!p.includes("\\"),"Owned restoration destination");
    need(Number.isInteger(d.bytes)&&d.bytes>=0&&d.sha256===d.content_key,"Destination hash/size");
    const c=req.contents[d.content_key];need(c&&c.sha256===d.sha256&&c.bytes===d.bytes,"Content exact descriptor");
    equal(ids.get(p),{path:p,sha256:d.sha256,bytes:d.bytes},"Protection row matches destination");
    requiredBytes+=d.bytes;
  }
  need(requiredBytes===req.required_bytes,"Total restoration bytes");
  need(Object.values(req.contents).reduce((n,x)=>n+x.bytes,0)===req.unique_bytes,"Unique bytes");
  for(const d of oldReq.destinations)equal(ds.get(d.path),d,"Predecessor destination exact");
  for(const [key,v] of Object.entries(oldReq.contents))equal(req.contents[key],v,"Predecessor payload locator exact");
  need(oldReq.destinations.length===2368&&Object.keys(oldReq.contents).length===1393,"Exact predecessor scope");
  equal(req.artifacts,oldReq.artifacts,"Runtime artifact identities unchanged");
  equal(req.runtime,oldReq.runtime,"Runtime contract unchanged");
  need(req.new_runtime_destination===stage+"/hosted_runtime","Fresh runtime destination");
  need(!ds.has(stage+"/hosted_runtime/NATIVE_RUNTIME_READY.json"),"Fresh runtime READY does not collide");
  const target=root+"/anchored_successor_normalization/native/lean/"+module.replaceAll(".","/")+".lean";
  need(!ds.has(target)&&!ds.has(target.replace(/\.lean$/,".olean"))&&req.new_target_object_in_inputs===false,"New target is not an input");
  const additions=json("restoration_additions.json");
  const added=Array.isArray(additions)?additions:additions.destinations||additions.files||additions.additions;
  if(Array.isArray(added))need(added.length===6,"Six restoration additions");
  const oldPaths=new Set(oldReq.destinations.map(x=>x.path)), delta=[...ds.keys()].filter(p=>!oldPaths.has(p));
  equal(delta.sort(),["previous_failure/verification.json","previous_failure/compile_receipt.json","previous_failure/compiler.log","previous_failure/source.lean.snapshot","source_api_review.json","declaration_progress_contract.json"].map(p=>stage+"/"+p).sort(),"Only six new paths");
  equal(inventory.modules,oldInventory.modules,"All 87 original import rows unchanged");
  need(inventory.modules.length===87&&new Set(inventory.modules.map(x=>x.module)).size===87,"Unique accepted imports");
  const byName=new Map(inventory.modules.map(x=>[x.module,x]));
  const expectedDirect=["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause","P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseSemantics"];
  equal(inventory.direct_p196_imports,expectedDirect,"Exact direct imports");
  equal([...src.matchAll(/^import (P196\.\S+)$/gm)].map(m=>m[1]),expectedDirect,"Lean direct import source");
  const reached=new Set(),todo=expectedDirect.slice();let steps=0;
  while(todo.length){need(++steps<1024,"Bounded graph traversal");const name=todo.pop();if(reached.has(name))continue;need(byName.has(name),"Accepted import exists");reached.add(name);for(const d of byName.get(name).direct_p196_imports)todo.push(d);}
  need(reached.size===87&&!reached.has(module),"Full 87/88 transitive graph");
  for(const r of inventory.modules)for(const role of ["source","object"]) {
    const p=root+"/"+r[role],d=ds.get(p);need(d&&d.sha256===r[role+"_sha256"]&&d.bytes===r[role+"_bytes"],"Original imported pair protected");
  }
  need(inventory.source_sha256===sourceSHA&&inventory.source_bytes===22414,"Inventory current source header");
  equal(endpoint.endpoints,plan.endpoints,"All four endpoints");need(endpoint.source_sha256===sourceSHA&&endpoint.source_bytes===22414,"Endpoint source header");
  need(endpoint.execution_authorized===false&&endpoint.actual_object===null&&endpoint.actual_compile_receipt===null,"Endpoint actual slots remain null");
  const peer=json("compile_source/independent_source_API_review.json"),record=json("reference/resource_repair_source_record.json"),progress=json("reference/declaration_progress_contract.json");
  need(peer.status==="PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_RESOURCE_REPAIR_SOURCE_API"&&peer.repair_index===2,"Current source/API peer");
  need(peer.reviewed_commit===plan.compile_preparation_commit&&peer.source_sha256===sourceSHA&&peer.source_bytes===22414,"Peer exact source");
  need(peer.target_elaboration_verified===false&&peer.execution_authorized===false&&peer.resource_behavior==="UNOBSERVED","Peer no execution claim");
  need(record.schema==="p196-profile-factored-numeric-correspondence-proof-resource-repair2-source-v1"&&record.source.sha256===sourceSHA&&record.source.bytes===22414,"Actual source-record schema");
  need(record.previous_source.sha256===oldSourceSHA&&record.original_intake_closed===true,"Source previous failure preserved");
  need(progress.maximum_calls===24&&progress.maximum_raw_marker_bytes===1062&&progress.actual_emission_observed===false&&progress.fixed_path===null,"Fixed diagnostic bound");
  equal([...src.matchAll(/^factored_decl_progress "([^"]+)"$/gm)].map(m=>m[1]),progress.markers.map(x=>x.label),"24 actual literal markers");
  need(src.includes("set_option stderrAsMessages false")&&src.includes("stream.flush")&&src.includes("IO.getStderr"),"Existing stderr and flush");
  const failure=json("previous_failure/verification.json"),prior=json("previous_failure/compile_receipt.json");
  equal([failure.source_commit,failure.run_id,failure.job_id,failure.attempt],["0a974d511d3ae9093137a68ad92d0a466399e0f1",51878885792,160393302498,1],"Exact latest original identity");
  need(failure.actual_compile_status==="TIMEOUT"&&prior.status==="TIMEOUT"&&failure.returncode===null&&prior.returncode===null,"Actual timeout record");
  need(failure.source.sha256===oldSourceSHA&&prior.source_sha256===oldSourceSHA&&failure.actual_object===null&&!("object_sha256" in prior),"Original source/no object");
  need(failure.original_intake_closed===true&&failure.original_log_acquisitions===1&&failure.original_decoder_invocations===1&&failure.same_source_automatic_retry_authorized===false,"Closed original intake");
  for(const key of ["old_source_reruns","old_import_compiles","old_proof_replays","official_replays","fresh_imported_axiom_audits"])need(failure[key]===0,"Original actual zero: "+key);
  need(prior.timeout_seconds===60&&prior.virtual_memory_limit_bytes===8589934592&&prior.command.includes("-j1")&&prior.command.includes("-s262144")&&prior.command.includes("-DwarningAsError=true"),"Original strict limits");
  const priorMap=Object.fromEntries(oldInputs.protected_files.map(x=>[x.path,x.sha256]));priorMap[target]=oldSourceSHA;
  equal(prior.protected_inputs_before,priorMap,"All 2369 original protections before");equal(prior.protected_inputs_after,priorMap,"All 2369 original protections after");
  need(Object.keys(priorMap).length===2369&&prior.protected_inputs_unchanged===true,"Original complete protection count");
  pin("previous_failure/source.lean.snapshot",oldSourceSHA,19315);
  equal(read("previous_failure/compiler.log"),"libc++abi: terminating due to uncaught exception of type std::bad_alloc: std::bad_alloc\n","Exact 88-byte failure message");
  const firstReceipt=json("original_failure/compile_receipt.json"),firstInputs=json("reference/original_first_compile_inputs.json");
  const firstMap=Object.fromEntries(firstInputs.protected_files.map(x=>[x.path,x.sha256]));firstMap[target]=plan.original_failed_source_sha256;
  need(Object.keys(firstMap).length===2364,"First failure scope retained");
  equal(firstReceipt.protected_inputs_before,firstMap,"First original protection before");equal(firstReceipt.protected_inputs_after,firstMap,"First original protection after");
  const parentManifest=json(oldHistory+"source_manifest.json");
  const parentRows=parentManifest.files.concat([{path:"source_manifest.json",...H(read(oldHistory+"source_manifest.json"))}]);
  need(parentRows.length===168,"All original 168 packet paths");
  for(const r of parentRows){const d=descriptors[oldHistory+r.path];need(d&&d.sha256===r.sha256&&d.bytes===r.bytes&&(!r.git_blob||d.git_blob===r.git_blob),"Exact preserved predecessor path: "+r.path);}
  const sourceManifest=json("reference/resource_repair_source_manifest.json"),parentInventory=json("history/parent_source_inventory.json");
  need(parentInventory.commit===plan.compile_preparation_commit&&parentInventory.prefix===plan.parent_source_prefix&&parentInventory.files.length===108,"Actual 108-file source checkout");
  const expectedSourceRows=sourceManifest.files.concat([{path:"source_manifest.json",...H(read("reference/resource_repair_source_manifest.json"))}]);
  need(expectedSourceRows.length===108,"Current source manifest count");
  const parentFiles=new Map(parentInventory.files.map(x=>[x.path,x]));
  for(const r of expectedSourceRows){const d=parentFiles.get(r.path);need(d&&d.sha256===r.sha256&&d.bytes===r.bytes&&(!r.git_blob||d.git_blob===r.git_blob),"Source checkout path identity");}
  const summary=json("derivations/summary.json");let ops=0,subs=0;
  for(const info of summary.programs) {
    const d=json("derivations/"+info.path.replaceAll("/","__")+".json");
    let s=read(oldHistory+info.path);
    need(H(s).sha256===d.parent_sha256,"Derivative parent hash");
    for(const e of d.operations){
      need(e.from.length>0&&e.count>0&&e.count<4096,"Finite literal operation");
      const parts=s.split(e.from);need(parts.length-1===e.count,"Exact source occurrence count");
      need(H(s).sha256===e.input_sha256,"Operation predecessor");
      s=parts.join(e.to);need(H(s).sha256===e.output_sha256,"Operation successor");ops++;subs+=e.count;
    }
    equal(s,read(info.path),"Exact forward source derivative");
    for(const e of d.operations.slice().reverse()){
      need(H(s).sha256===e.output_sha256,"Inverse input");
      for(const at of e.positions_in_output.slice().reverse()){need(s.slice(at,at+e.to.length)===e.to,"Inverse exact offset");s=s.slice(0,at)+e.from+s.slice(at+e.to.length);}
      need(H(s).sha256===e.input_sha256,"Inverse output");
    }
    equal(s,read(oldHistory+info.path),"Exact inverse to accepted parent");
  }
  equal([ops,subs,summary.operation_count,summary.replacement_count],[39,59,39,59],"39 operations / 59 substitutions");
  const blocks=json("derivations/unchanged_source_blocks.json");
  const records=Array.isArray(blocks)?blocks:blocks.blocks||blocks.functions||blocks.unchanged;
  need(Array.isArray(records)&&records.length===47,"47 unchanged function blocks");
  function block(s,name){const lines=s.split("\n"),i=lines.findIndex(x=>new RegExp("^[ \\t]*(?:def|class) "+name+"[(:]").test(x));need(i>=0,"Named source block");const indent=lines[i].length-lines[i].trimStart().length;let end=lines.length;for(let j=i+1;j<lines.length;j++){const t=lines[j].trimStart();if(t===""||t.startsWith("#"))continue;if(lines[j].length-t.length<=indent){end=j;break;}}return lines.slice(i,end).join("\n").trimEnd();}
  for(const r of records){const a=block(read(oldHistory+r.file),r.name),b=block(read(r.file),r.name);equal(a,b,"Unchanged source block");need(H(b).sha256===r.sha256&&H(b).bytes===r.bytes,"Unchanged source block identity");}
  const guard=read("require_actual_dependencies.py"),coordinator=read("run_first_compile.py"),restorer=read("restore_inputs.py"),installer=read("install_new_source.py"),harness=read("compile_source/harness/compile_new_module.py"),workflow=read("workflow.yml.draft");
  need(coordinator.includes("PLAN_SHA = '"+descriptors["plan.json"].sha256+"'"),"Coordinator exact plan literal");
  need(restorer.includes("REQUIREMENTS_SHA = '"+descriptors["requirements.json"].sha256+"'"),"Restorer exact requirements literal");
  need(installer.includes("hexdigest()=='"+descriptors["compile_source/first_compile_contract.json"].sha256+"'"),"Installer exact contract literal");
  need(coordinator.includes("checked(stage / 'source.lean.snapshot', plan['source_sha256'], 22414)")&&coordinator.includes("TARGET, plan['source_sha256'], 22414"),"Both concrete source-size gates");
  for(const t of ["-j1","-s","-DwarningAsError=true","resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))"])need(harness.includes(t),"Strict harness option: "+t);
  need(coordinator.includes("len(parent_inventory['files']) == 108"),"Exact source path count consumer");
  need(workflow.includes(plan.branch)&&workflow.includes(packagePath)&&workflow.includes("cancel-in-progress: false")&&workflow.includes("timeout-minutes: 45")&&workflow.includes("actions/upload-artifact@v4"),"Fresh workflow and retention");
  need(guard.indexOf("require_previous_repair_failure(package, plan)")>=0&&guard.includes("plan['source_sha256'] != prior['source_sha256']"),"Old source cannot execute unchanged");
  const scopes=[
    {text:guard.slice(guard.indexOf("def require_previous_repair_failure"),guard.indexOf("def require_dependencies")),vars:{previous_inputs:"reference/previous_resource_repair_inputs.json",previous_requirements:"reference/previous_resource_repair_requirements.json",failure:"previous_failure/verification.json",prior:"previous_failure/compile_receipt.json",progress:"reference/declaration_progress_contract.json",plan:"plan.json"}},
    {text:guard.slice(guard.indexOf("def require_dependencies")),vars:{boundary:"reference/original_source_record.json",source_inventory:"reference/recovered_dependency_inventory.json",original:"reference/accepted_numeric_import_inventory.json",base:"reference/accepted_numeric_first_official_requirements.json",source_review:"reference/original_source_API_review.json",repair_review:"compile_source/independent_source_API_review.json",repair:"reference/resource_repair_source_record.json",binding:"dependency_binding.json",contracts:"acceptance_contracts.json",inventory:"compile_source/harness/import_inventory.json",inputs:"compile_source/harness/execution_inputs.json",requirements:"requirements.json",plan:"plan.json"}}
  ];
  for(const scope of scopes)for(const [variable,path]of Object.entries(scope.vars)){
    const value=json(path),pattern=new RegExp("\\b"+variable+"((?:\\['[^']+'\\])+)","g");
    for(const m of scope.text.matchAll(pattern)){
      const keys=[...m[1].matchAll(/\['([^']+)'\]/g)].map(x=>x[1]);let v=value;
      for(const key of keys){need(v!==null&&typeof v==="object"&&Object.hasOwn(v,key),"Actual JSON selector: "+variable+m[1]+" in "+path);v=v[key];}
      fieldReads.push({variable,path,keys,type:v===null?"null":Array.isArray(v)?"array":typeof v});
    }
  }
  const stdout=json("stdout_export_contract.json"),producer=read("print_retained_diagnostics.py");
  need(stdout.files_planned===23&&stdout.fixed_roles.length===23&&stdout.maximum_file_bytes===2097152&&stdout.maximum_total_bytes===8388608&&stdout.chunk_bytes===3072,"Bounded 23-role producer");
  need(stdout.producer_sha256===descriptors["print_retained_diagnostics.py"].sha256&&stdout.source_sha256===sourceSHA&&producer.includes(stdout.protocol_schema),"Producer exact source/protocol");
  const roles=[...producer.matchAll(/\('([^']+)', (package|STATE|D|STAGING|ATTEMPT) \/ '([^']+)', (workspace|ROOT|STAGING)\)/g)].map(m=>({role:m[1],base:m[2],relative_path:m[3],bound_root:m[4]}));
  equal(roles,stdout.fixed_roles.map(({role,base,relative_path,bound_root})=>({role,base,relative_path,bound_root})),"All 23 producer selectors match contract");
  for(const k of ["actual_source_commit","actual_run_id","actual_job_id","actual_run_attempt","actual_log_sha256","actual_artifact_id"])need(stdout[k]===null,"Unbound producer original field");
  const expected=request.expected_consumer_fields;
  need(expected.status===plan.required_review_status&&expected.repair_index===2&&expected.source_sha256===sourceSHA&&expected.source_bytes===22414,"Required final review consumer scope");
  for(const [key,path] of Object.entries({...programMap,plan_sha256:"plan.json",coordinator_sha256:"run_first_compile.py"}))if(key in expected)need(expected[key]===descriptors[path].sha256,"Final review consumer pin: "+key);
  need(!descriptors["dispatch.json"]&&!descriptors["independent_hosted_review.json"],"No activation artifacts in source packet");
  return {
    result:{schema:"p196-factored-resource-repair2-source-metadata-validation-v1",status:"PASS_SOURCE_METADATA_ONLY",checks,source_sha256:sourceSHA,source_bytes:22414,repair_index:2,accepted_dependencies:87,target_closure:88,protected_paths:2374,distinct_payloads:1399,prospective_compile_protections:2375,original_packet_paths:168,source_checkout_paths:108,exact_source_operations:39,exact_source_substitutions:59,unchanged_source_blocks:47,json_selector_reads:fieldReads.length,progress_markers:24,maximum_progress_raw_bytes:1062,subject_calls:0,AST_calls:0,compiler_calls:0,checker_calls:0,old_source_reruns:0,original_intake_calls:0,activation_calls:0},
    field_access_audit:{schema:"p196-factored-resource-repair2-json-field-access-audit-v1",status:"PASS_ALL_SCOPED_LITERAL_SELECTORS_PRESENT",reads:fieldReads,scope:"Every literal JSON-key chain in the newly added previous-failure guard and the current dependency guard, bound to exact raw fixture paths. Dynamic row selectors and equality predicates are checked separately by the bounded metadata validator; unchanged imported-proof helper bodies retain their accepted parent review.",subject_calls:0}
  };
}
