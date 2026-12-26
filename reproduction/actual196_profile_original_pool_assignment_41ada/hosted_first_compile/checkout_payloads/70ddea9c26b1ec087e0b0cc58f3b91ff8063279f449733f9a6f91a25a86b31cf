function verifyRepairCompilePreparation(files,preserved,oldInputsRaw,oldInventoryRaw,requirementsRaw,actualReceiptRaw,hash,byteLength){
 const checks=[];const need=(b,n)=>{checks.push({name:n,pass:!!b});if(!b)throw new Error(n)};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const inputs=JSON.parse(files["harness/execution_inputs.json"]),inv=JSON.parse(files["harness/import_inventory.json"]),ep=JSON.parse(files["harness/endpoint_plan.json"]),plan=JSON.parse(files["first_compile_plan.json"]);
 const oldInputs=JSON.parse(oldInputsRaw),oldInv=JSON.parse(oldInventoryRaw),req=JSON.parse(requirementsRaw),cr=JSON.parse(actualReceiptRaw);
 need(same(inputs.protected_files,oldInputs.protected_files),"all 819 protection rows byte-identical");
 need(inputs.protected_files.length===819&&new Set(inputs.protected_files.map(x=>x.path)).size===819,"unique 819 accepted paths");
 need(same(inv.modules,oldInv.modules)&&inv.modules.length===79,"all 79 accepted pairs and import-graph rows unchanged");
 need(inv.prospective_total_module_closure===80&&ep.prospective_complete_closure===80,"exact target closure 80");
 const map=Object.fromEntries(inputs.protected_files.map(x=>[x.path,x.sha256]));
 const sm=x=>JSON.stringify(Object.entries(x).sort());
 need(sm(map)===sm(Object.fromEntries(req.destinations.map(x=>[x.path,x.sha256]))),"unchanged original restoration map");
 need(req.required_paths===819&&Object.keys(req.contents).length===542,"819 paths from 542 immutable payloads");
 for(const row of inv.modules){
  need(map["/workspace/scratch/41adaf5a294f/"+row.source]===row.source_sha256,"accepted source "+row.module);
  need(map["/workspace/scratch/41adaf5a294f/"+row.object]===row.object_sha256&&row.object_bytes>=64,"accepted object "+row.module);
 }
 const graph=Object.fromEntries(inv.modules.map(r=>[r.module,r.direct_p196_imports]));const seen=new Set(),todo=[...inv.direct_imports];
 while(todo.length){const x=todo.pop();if(seen.has(x))continue;need(Object.hasOwn(graph,x),"closure import present "+x);seen.add(x);todo.push(...graph[x]);}
 need(seen.size===79&&!seen.has(plan.module),"exact transitive closure contains no target object");
 need(inputs.source_sha256===hash(files["ProfileReachDepth.lean.txt"])&&plan.source_sha256===inputs.source_sha256&&ep.source_sha256===inputs.source_sha256,"same repaired source binding");
 need(byteLength(files["ProfileReachDepth.lean.txt"])===16421,"exact repaired source bytes");
 need(plan.endpoint_count===8&&ep.endpoints.length===8,"eight unchanged endpoints");
 need(plan.source_review_sha256===hash(files["independent_source_review.json"]),"exact independent mathematical repair review");
 need(plan.harness_sha256===hash(files["harness/compile_new_module.py"])&&plan.execution_inputs_sha256===hash(files["harness/execution_inputs.json"]),"compile helper and inputs bound");
 need(plan.inventory_sha256===hash(files["harness/import_inventory.json"])&&plan.endpoint_plan_sha256===hash(files["harness/endpoint_plan.json"]),"exact current inventory and endpoint plan");
 need(plan.first_timeout_seconds===60&&plan.max_seconds===1200&&plan.address_space_limit_bytes===8589934592&&plan.stack_kib===262144&&plan.lean_threads===1,"unchanged strict resource bounds");
 need(["operations_review_sha256","first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object"].every(k=>plan[k]===null),"future actual identities and operations review remain null");
 need(cr.status==="COMPILER_ERROR"&&cr.returncode===1&&cr.protected_inputs_unchanged===true&&!Object.hasOwn(cr,"object_sha256"),"original compiler failure remains unaccepted");
 const fail=JSON.parse(files["original_failure_boundary.json"]);
 need(sm(cr.protected_inputs_before)===sm(cr.protected_inputs_after)&&Object.keys(cr.protected_inputs_before).length===820,"actual original protections unchanged");
 const target="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileReachDepth.lean";
 need(sm(cr.protected_inputs_before)===sm({...map,[target]:fail.original_source_sha256}),"actual 820 map equals original accepted819 plus failed source");
 need(hash(files["history/original_failure/receipt.json"])===fail.original_receipt_sha256&&hash(files["history/original_failure/compiler.log"])===fail.original_log_sha256,"exact original receipt and log preserved");
 need(hash(files["history/original_failure/source.lean.txt"])===fail.original_source_sha256,"exact original failed source preserved");
 const d=JSON.parse(files["derivation.json"]);let raw=files["harness/compile_new_module.py"];
 for(const e of [...d.harness.edits].reverse()){for(const pos of [...e.result_positions].reverse()){need(raw.slice(pos,pos+e.new.length)===e.new,"harness inverse token");raw=raw.slice(0,pos)+e.old+raw.slice(pos+e.new.length);}need(hash(raw)===e.before_sha256,"harness inverse digest");}
 need(hash(raw)==="18643324e6e25594981914661cc54a7c8632537d3255032ef68643e67ecb6265","whole helper inverse restores reviewed original");
 need(Object.keys(preserved).filter(p=>p.startsWith("history/original_first_compile_preparation/")).length===77,"entire original 77-file preparation retained");
 for(const [path,row]of Object.entries(preserved)){need(!path.startsWith("/")&&!path.split("/").includes("..")&&/^[a-f0-9]{40}$/.test(row.sha)&&/^[a-f0-9]{64}$/.test(row.sha256)&&Number.isInteger(row.bytes),"preserved immutable file "+path);}
 return{schema:"p196-depth-repair-compile-source-metadata-checks-v1",status:"PASS_SOURCE_METADATA_ONLY",checks,total_checks:checks.length,accepted_dependencies:79,closure:80,old_protected_paths:819,compiler_calls:0,checker_calls:0,AST_calls:0,restoration_calls:0,proof_replays:0,original_artifact_downloads:0,original_archive_scans:0};
}
