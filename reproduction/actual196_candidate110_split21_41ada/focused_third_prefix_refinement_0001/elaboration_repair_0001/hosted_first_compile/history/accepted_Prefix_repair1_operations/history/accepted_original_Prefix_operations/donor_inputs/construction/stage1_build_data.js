function constructDepthThreeDataStage1(D, S, peer, root, task, H) {
  const clone=x=>JSON.parse(JSON.stringify(x)), get=path=>JSON.parse(D["donor_inputs/"+path].raw);
  const short="DepthThreeAliasSeparation0001", oldShort="GuardedHornSeparation0001";
  const snake="depth_three_alias_separation_0001", kebab="depth-three-alias-separation-0001";
  const ns="Agent104.DFASafety.NativeRefinements."+short, module="P196.FoldedDFAMonitor.NativeRefinements."+short;
  const packagePath="reproduction/actual196_candidate110_split21_41ada/"+snake+"/hosted_first_compile";
  const runtime="/workspace/scratch/41adaf5a294f/"+snake+"/first_compile";
  const rename=s=>s.replaceAll(oldShort,short).replaceAll("guarded_horn_separation_0001",snake).replaceAll("guarded-horn-separation-0001",kebab).replaceAll("GUARDED_HORN_SEPARATION_0001","DEPTH_THREE_ALIAS_SEPARATION_0001").replaceAll("persistent_quotient_separation_0001",snake);
  const mapNames=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(mapNames):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[rename(k),mapNames(v)])):x;
  const endpoints=["new_negative_chain_checked","negative_head_rejected","accepted_positive_requires_separation"].map(n=>ns+"."+n);
  const out={},add=(path,value)=>{const raw=JSON.stringify(value,null,2)+"\n";out[path]={raw,pin:H.pinText(raw),value,new_raw:true};return out[path];};
  const alias=(path,x)=>{out[path]={raw:x.raw,pin:x.pin,new_raw:false};return out[path];};
  const desc=(path,full=false)=>full?{path,...out[path].pin}:{path,bytes:out[path].pin.bytes,sha256:out[path].pin.sha256};
  alias("compile_source/"+short+".lean.txt",S.source);
  alias("compile_source/independent_source_API_review.json",peer);
  alias("reference/current_Root_source_API_review.json",root);
  alias("accepted_imports.json",D["donor_inputs/accepted_imports.json"]);
  const manifest=get("source_manifest.json"),entries=manifest.files??manifest.entries;
  const rowByPath=new Map(entries.map(x=>[x.path,x]));
  for(const k of ["reference/current_custody_inventory.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","download_bootstrap_artifacts.py","restore_runtime_portable.py"]){
    const row=rowByPath.get(k);if(!row)throw new Error("Missing donor support "+k);
    out[k]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob??row.blob},new_raw:false};
  }
  for(const k of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"])out["helpers/"+k]={...out[k]};
  const inv=mapNames(get("reference/accepted_source_inventory.json"));
  inv.module=module;inv.source_sha256=task.source.sha256;inv.source_bytes=task.source.bytes;inv.source_review_commit=task.independent_API_commit;inv.Root_source_API_commit=task.root_API_commit;
  inv.donor_source_inventory={commit:"e57eefc67ee9856d2d2303b794b38c1e694720fd",...D["donor_inputs/reference/accepted_source_inventory.json"].pin};
  add("reference/accepted_source_inventory.json",inv);
  const runtimeInv=mapNames(get("compile_source/harness/import_inventory.json"));
  Object.assign(runtimeInv,{module,source_sha256:task.source.sha256,source_bytes:task.source.bytes,source_inventory_sha256:out["reference/accepted_source_inventory.json"].pin.sha256});
  add("compile_source/harness/import_inventory.json",runtimeInv);
  const ep=mapNames(get("compile_source/harness/endpoint_plan.json"));Object.assign(ep,{module,namespace:ns,endpoint_count:3,endpoints:endpoints.map(q=>({name:q.split(".").pop(),qualified_name:q,compiled:false,official_audited:false})),source:clone(task.source)});
  add("compile_source/harness/endpoint_plan.json",ep);
  const oldReq=get("requirements.json"),req=mapNames(oldReq);
  req.compile_preparation_commit=task.source_commit;req.destinations=[];req.contents={};
  for(const row of oldReq.destinations){
    const oldC=oldReq.contents[row.content_key],c=clone(oldC),newRow=mapNames(row);
    if(c.package_path){
      c.package_path=rename(c.package_path);const target=out[c.package_path];
      if(!target)throw new Error("Missing exact package input "+c.package_path);
      c.blob=target.pin.git_blob;c.sha256=target.pin.sha256;c.bytes=target.pin.bytes;c.origin="EXACT_CURRENT_DEPTH_THREE_SOURCE_API_OR_UNCHANGED_ACCEPTED_IMPORT_EVIDENCE";
      newRow.sha256=c.sha256;newRow.bytes=c.bytes;newRow.content_key=c.sha256;
    }
    req.destinations.push(newRow);req.contents[newRow.content_key]=c;
  }
  req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;req.required_bytes=req.destinations.reduce((n,r)=>n+r.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((n,r)=>n+r.bytes,0);
  add("requirements.json",req);
  const index=mapNames(get("checkout_payload_index.json"));index.entries=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  const parts=[];for(const e of index.entries){parts.push(...H.utf8Bytes("100644 "+e.sha256+"\0"));for(let n=0;n<e.git_blob.length;n+=2)parts.push(parseInt(e.git_blob.slice(n,n+2),16));}
  index.git_tree=H.sha1Bytes([...H.utf8Bytes("tree "+parts.length+"\0"),...parts]);index.entry_count=index.entries.length;index.direct_content_rows=index.entries.length;index.total_payload_bytes=index.entries.reduce((s,r)=>s+r.bytes,0);index.direct_content_bytes=index.total_payload_bytes;index.maximum_payload_bytes=Math.max(...index.entries.map(r=>r.bytes));index.origin_requirements=desc("requirements.json");index.requirements_sha256=out["requirements.json"].pin.sha256;
  add("checkout_payload_index.json",index);
  const transport=mapNames(get("checkout_transport_contract.json"));Object.assign(transport,{scope:short+" first strict compile, same-object kernel replay and fresh three-endpoint audit on the unchanged accepted Core closure",endpoint_count:3,source_bytes:task.source.bytes,source_sha256:task.source.sha256,original_reviewed_source_commit:task.source_commit,requirements:desc("requirements.json",true)});
  transport.checkout={relative_directory:"checkout_payloads",git_tree:index.git_tree,unique_payloads:index.entry_count,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,index:desc("checkout_payload_index.json")};
  transport.donor={commit:"e57eefc67ee9856d2d2303b794b38c1e694720fd",requirements:D["donor_inputs/requirements.json"].pin,checkout:D["donor_inputs/checkout_payload_index.json"].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2};
  add("checkout_transport_contract.json",transport);
  const execution=mapNames(get("compile_source/harness/execution_inputs.json"));Object.assign(execution,{module,source_sha256:task.source.sha256,source_bytes:task.source.bytes,import_inventory_sha256:out["compile_source/harness/import_inventory.json"].pin.sha256,requirements_sha256:out["requirements.json"].pin.sha256,protected_files:req.destinations.map(({path,bytes,sha256})=>({path,sha256,bytes}))});
  add("compile_source/harness/execution_inputs.json",execution);
  const contracts=mapNames(get("acceptance_contracts.json")),pv=JSON.parse(peer.raw),rv=JSON.parse(root.raw);
  const pick=(o,ks)=>Object.fromEntries(ks.map(k=>{if(!(k in o))throw new Error("Missing genuine selector "+k);return [k,clone(o[k])];}));
  contracts.source_api={required_status:pv.status,required_subject_commit:task.source_commit,actual_review:desc("compile_source/independent_source_API_review.json"),required_fields:pick(pv,["schema","status","reviewed_commit","module","namespace","source","source_bytes","source_sha256","source_git_blob","ordered_endpoints","endpoint_count","direct_imports","accepted_imports","target_closure","source_status","source_only","compiled","full_kernel_acceptance","actual_endpoint_axioms","exact_scope","execution_counters","execution_authorized","P196"])};
  contracts.Root_source_api={accepted_commit:task.root_API_commit,actual_review:desc("reference/current_Root_source_API_review.json"),required_fields:pick(rv,["schema","status","module","source","source_commit","source_status","independent_review","ordered_endpoints","accepted_imports","target_closure","resource_contract","actual_endpoint_axioms","actual_object","compiler_calls","kernel_calls","full_kernel_acceptance","P196"])};
  contracts.source_inventory=desc("reference/accepted_source_inventory.json");
  add("acceptance_contracts.json",contracts);
  const binding=mapNames(get("dependency_binding.json"));Object.assign(binding,{source_commit:task.source_commit,module,source_sha256:task.source.sha256,source_bytes:task.source.bytes,source_api_review:desc("compile_source/independent_source_API_review.json"),original_source_inventory_sha256:out["reference/accepted_source_inventory.json"].pin.sha256,runtime_inventory_sha256:out["compile_source/harness/import_inventory.json"].pin.sha256,Root_source_api_review:desc("reference/current_Root_source_API_review.json"),Root_source_API_commit:task.root_API_commit});
  add("dependency_binding.json",binding);
  const shape=mapNames(get("expected_official_protection_shape.json"));shape.original_fixed_files=clone(execution.protected_files);shape.original_fixed_paths=clone(execution.protected_files);shape.module=module;
  add("expected_official_protection_shape.json",shape);
  const sourceFiles=[["DepthThreeAliasSeparation0001.lean",S.source],["novelty_scope.json",S["novelty_scope.json"]],["prior_conditional_source.lean",S["prior_conditional_source.lean"]],["prior_conditional_source_review.json",S["prior_conditional_source_review.json"]],["source_API_review_request.json",S["source_API_review_request.json"]]];
  add("history/parent_source_inventory.json",{schema:"p196.depth_three_alias.exact_source_parent_inventory.v1",commit:task.source_commit,tree:task.source_tree,prefix:task.source_prefix,files:sourceFiles.map(([path,x])=>({path,mode:"100644",...x.pin}))});
  for(const [name,x]of sourceFiles)alias("prepared_source/"+name,x);
  add("metadata/first_attempt_budget.json",{schema:"p196.depth_three_alias.first_attempt_budget.v1",status:"SOURCE_ONLY_UNMEASURED_BOUNDED_FIRST_ATTEMPT",source:clone(task.source),retained_workload:{prospective_physical_transitions:3,prospective_terminal_bad_check:1,ordered_public_endpoints:3,physical_checks_executed:0},first_compile_timeout_seconds:60,same_object_kernel_timeout_seconds:60,fresh_three_endpoint_audit_timeout_seconds:60,scheduled_proof_stage_budget_seconds:180,compile_child_outer_timeout_seconds:180,official_child_outer_timeout_seconds:180,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,rationale:"One unchanged 2317-byte source with one prospective three-transition and terminal checkBadChain certificate. Runtime is unmeasured. One target compile, one same-object kernel replay and one fresh three-endpoint audit each have an independent 60-second bound.",profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null});
  return {files:out,config:{short,snake,kebab,namespace:ns,module,package:packagePath,runtime,endpoints,branch:"research/41ada-"+kebab+"-first-compile",workflow_path:".github/workflows/research-41ada-"+kebab+"-first-compile.yml"},counts:{restores:req.required_paths,contents:req.distinct_payloads,checkout:index.entry_count,checkout_bytes:index.total_payload_bytes,checkout_max:index.maximum_payload_bytes,checkout_tree:index.git_tree}};
}