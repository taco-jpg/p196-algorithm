/* Source-only exact frozen-file selection corresponding to the reviewed freezer. */
function(requirements,actualReceipt,evidence){
 const root="/workspace/scratch/41adaf5a294f",d=root+"/profile_compact_native_witness/compile_repair_0001",g=d+"/official_gate";
 const byPath=new Map(requirements.destinations.map(r=>[r.path,r])),keep=new Map(),reasons={};
 const add=(p,why,expected)=>{const r=byPath.get(p);if(!r)throw Error("Missing freezer input "+p);if(expected&&r.sha256!==expected)throw Error("Freezer input digest "+p);keep.set(p,{sha256:r.sha256,bytes:r.bytes});(reasons[p]??=[]).push(why);};
 for(const[p,h]of Object.entries(actualReceipt.protected_inputs_before))add(p,"Original complete2850 compile map",h);
 const rooted=p=>p.startsWith(root+'/')?p:root+'/'+p;
 for(const [name,report]of Object.entries(evidence.parents)){
  for(const[p,h]of Object.entries(report.protected_inputs))add(rooted(p),"Exact "+name+" inherited protection",h);
  for(const[p,h]of Object.entries(report.additional_protected_inputs||{}))add(rooted(p),"Exact "+name+" additional protection",h);
 }
 for(const r of evidence.reverse_manifest.files)add(root+"/collector_reverse_correspondence/accepted_result/"+r.path,"Original Reverse accepted manifest",r.sha256);
 add(root+"/collector_reverse_correspondence/accepted_result/accepted_result_manifest.json","Original Reverse accepted manifest identity");
 for(const row of evidence.inventory.modules){
  const stem=root+"/anchored_successor_normalization/native/lean/"+row.module.replaceAll(".","/");
  add(stem+".lean","Actual closure source",row.source_sha256);
  add(stem+".olean","Actual closure object",row.object_sha256);
 }
 const common=["collector_reverse_correspondence/verification.json","inactive_tail_concrete_witness/verification.json","inactive_tail_canonicalization/native_witness/verification.json","inactive_tail_canonicalization/native_witness/import_recovery/accepted_imports_restoration.json","inactive_tail_concrete_witness/import_recovery/independent_source_review.json","inactive_tail_canonicalization/verification.json","anchored_reachable_constructor/verification.json","anchored_reachable_normalization/verification.json","anchored_successor_normalization/verification.json","inactive_tail_concrete_witness/import_recovery/accepted_imports_restoration.json","collector_reverse_correspondence/official_gate/independent_replay_review.json","profile_rc_least_witness/verification.json"];
 for(const p of common)add(root+"/"+p,"Explicit unchanged ancestor keep selection");
 const dirs=[d+"/compile_preparation_history/",d+"/compile_history/",d+"/source_packet/",d+"/harness/history/",d+"/prepared_source/",d+"/hosted_first_compile/",d+"/original_hosted_compile_source/",d+"/original_compile_evidence/",d+"/actual_dependency_evidence/",g+"/history/"];
 for(const r of requirements.destinations){
  if(dirs.some(p=>r.path.startsWith(p)))add(r.path,"Exact retained directory selection");
  if(r.path.startsWith(d+"/original_compile_evidence/"))add(r.path,"Complete original custody aliases including actual strict acceptance");
 }
 add(d+"/hosted_runtime/NATIVE_RUNTIME_READY.json","Explicit original READY");
 const fixed=[
 "first_compile_installation.json","harness/execution_inputs.json","harness/endpoint_plan.json","first_compile_operations_review.json",
 "harness/import_inventory.json","harness/compile_new_module.py","original_hosted_compile_source/source_manifest.json","source_api_review.json",
 "hosted_first_compile/compiled_only_report.json","compile_preparation/harness/endpoint_plan.json",
 "official_gate/source_scope.py.inc","official_gate/run_first_replay.py.template","official_gate/replay_owned_module.py",
 "official_gate/wrapper_derivation.json","official_gate/history/accepted_family_wrapper.py.template","official_gate/freeze_actual_plan.py",
 "official_gate/accepted_dependency_contracts.json","official_gate/freezer_derivation.json","official_gate/scope_derivation.json","official_gate/source_preparation.json",
 "official_gate/manifest.json","official_gate/actual_inputs.json","official_gate/independent_scope_template_review.json"
 ];
 for(const p of fixed)add(d+"/"+p,"Explicit reviewed freezer keep selection");
 for(const p of ["profile_rc_least_witness/official_gate/run_first_replay.py","profile_rc_least_witness/official_gate/independent_replay_review.json"])add(root+"/"+p,"Canonical accepted Rc alias");
 const object=root+"/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileCompactNativeWitness.olean";
 add(object,"Genuine new target object",actualReceipt.object_sha256);
 const files=Object.fromEntries([...keep].sort(([a],[b])=>a<b?-1:a>b?1:0).map(([p,pin])=>[p.slice(root.length+1),pin]));
 return{files,reasons,omitted:requirements.destinations.filter(r=>!keep.has(r.path))};
}
