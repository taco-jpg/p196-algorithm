function prepareSiblingBase(parentFiles, primaryText, reviewText, publication, H, U) {
 const need=(x,m)=>{if(!x)throw Error(m)},dump=x=>JSON.stringify(x,null,2)+"\n";
 const ROOT="/workspace/scratch/41adaf5a294f/",PREFIX="reproduction/actual196_finite_cut_chain_41ada/accepted_result";
 const primary=JSON.parse(primaryText),review=JSON.parse(reviewText);
 need(primary.status==="PASS"&&primary.module_count===3&&primary.fresh_kernel_replays===3&&primary.fresh_endpoint_audits===11&&primary.incomplete_modules===0,"Actual accepted three/eleven");
 need(review.status==="PASS_FIXED_CUT_CHAIN_ORIGINAL_VERIFICATION_ACCEPTANCE"&&review.primary_sha256===H(primaryText)&&review.logical_module_count===84,"Actual independent Root acceptance");
 const parent=JSON.parse(parentFiles["requirements.json"]),prior=JSON.parse(parentFiles["base_import_inventory.json"]);
 const original=Object.fromEntries(publication.files.filter(r=>r.path.startsWith("original_members/")).map(r=>["/"+r.path.slice(17),r]));
 const contents={...parent.contents},destinations=Object.fromEntries(parent.destinations.map(r=>[r.path,{...r}]));
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const exactKeys=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 need(prior.modules.length===81&&exactKeys(primary.accepted_module_pins,Object.fromEntries(prior.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]))),"Exact retained eighty-one imports");
 const loc=(r,commit="cf79dd81c3fed5dc66708d2b76336a603a5947f1",prefix=PREFIX)=>({
   kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:r.git_blob,sha256:r.sha256,bytes:r.bytes,commit,path:prefix+"/"+r.path});
 const add=(path,r,locator)=>{
   need(path.startsWith(ROOT)&&!path.includes("/../"),"Owned exact original destination");
   if(destinations[path])need(destinations[path].sha256===r.sha256&&destinations[path].bytes===r.bytes,"Unchanged existing destination "+path);
   else destinations[path]={path,sha256:r.sha256,bytes:r.bytes,content_key:r.sha256};
   if(contents[r.sha256])need(contents[r.sha256].bytes===r.bytes,"Unchanged existing payload");
   else contents[r.sha256]=locator;
 };
 const rows=prior.modules.map(r=>({...r})),targetCarriers={};
 for(const t of primary.modules){
   const source=t.files.find(x=>x.path.startsWith("sources/")),object=t.object_transport;
   need(source&&object&&source.sha256===t.source_sha256&&object.sha256===t.object_sha256,"Actual raw source/object carriers");
   const stem="anchored_successor_normalization/native/lean/"+t.module.replaceAll(".","/");
   const direct=t.name==="ProfileCutExactness"?"P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut":
     t.name==="ProfileFiniteCutClause"?"P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCutExactness":
     "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileFiniteCutClause";
   rows.push({module:t.module,direct_p196_imports:[direct],source:stem+".lean",source_sha256:t.source_sha256,
      source_bytes:source.bytes,source_git_blob:source.git_blob,object:stem+".olean",object_sha256:t.object_sha256,
      object_bytes:object.bytes,object_git_blob:object.git_blob});
   targetCarriers[ROOT+stem+".lean"]=source;targetCarriers[ROOT+stem+".olean"]=object;
 }
 need(rows.length===84&&new Set(rows.map(r=>r.module)).size===84,"Exactly eighty-four accepted modules");
 for(const [path,pin]of Object.entries(primary.protected_inputs)){
   if(destinations[path]){need(destinations[path].sha256===pin,"Original protected baseline unchanged");continue;}
   const r=original[path]||targetCarriers[path];need(r&&r.sha256===pin,"Exact original protection carrier "+path);
   add(path,r,loc(r));
 }
 const roles={};
 const role=(name,r,path,locator)=>{add(path,r,locator);roles[name]={path,sha256:r.sha256,bytes:r.bytes,git_blob:r.git_blob,
   repository:locator.repository,commit:locator.commit,published_path:locator.path};};
 role("primary",publication.verification,ROOT+"profile_separator_followup/accepted_base/verification.json",loc(publication.verification));
 const rr={path:"independent_review.json",sha256:H(reviewText),bytes:U(reviewText).length,git_blob:"438d49c0cbb0ff446946af4169126bfc0e233b10"};
 role("independent_review",rr,ROOT+"profile_separator_followup/accepted_base/independent_review.json",
      loc(rr,"c22ac98800d395541f7dc625d08ea03a31c7f99f","reproduction/actual196_finite_cut_chain_41ada/independent_full_acceptance"));
 const summaries=[];
 for(const t of primary.modules){
   const files=Object.fromEntries(t.files.map(x=>[x.path,x])),stem=ROOT+"profile_separator_followup/accepted_base/"+t.name+"/";
   const patterns={compile:"compile_receipt.json",compiler_log:"compiler.log",official:"official/receipt.json",invocation:"invocation.json",
     kernel_log:"official/official_kernel_replay.log",audit_log:"official/imported_axiom_audit.log",audit_query:"official/AxiomAudit.lean.txt",
     stage_verified:"stage_verified.json",official_plan:"actual_plan.json"};
   const keys={};
   for(const [key,suffix]of Object.entries(patterns)){
     const r=files["evidence/"+t.name+"/"+suffix];need(r,"Exact accepted raw role "+key);
     role(t.name+"_"+key,r,stem+suffix,loc(r));keys[key]=t.name+"_"+key;
   }
   for(const key of ["source","object"]){
     const r=key==="source"?t.files.find(x=>x.path.startsWith("sources/")):t.object_transport;
     const p=ROOT+"anchored_successor_normalization/native/lean/"+t.module.replaceAll(".","/")+(key==="source"?".lean":".olean");
     role(t.name+"_"+key,r,p,loc(r));keys[key]=t.name+"_"+key;
   }
   summaries.push({name:t.name,module:t.module,source_sha256:t.source_sha256,source_bytes:t.source_bytes,
      object_sha256:t.object_sha256,object_bytes:t.object_bytes,endpoints:t.endpoints,roles:keys});
 }
 const binding={schema:"p196-separator-followup-accepted-base-binding-v1",status:"BOUND_ACTUAL_ORIGINAL_CUT_CHAIN_FULL_ACCEPTANCE",
   accepted_dependency_count:84,original_base_count:81,original_module_count:3,original_endpoint_count:11,
   original_result_commit:"cf79dd81c3fed5dc66708d2b76336a603a5947f1",root_acceptance_commit:"c22ac98800d395541f7dc625d08ea03a31c7f99f",
   original_execution_commit:primary.official_execution_commit,original_run:primary.official_execution_run,
   original_job:primary.official_execution_job,roles,modules:summaries,target_objects:null};
 const inventory={schema:"p196-separator-followup-actual-base-import-inventory-v1",status:"EXACT_ALREADY_ACCEPTED_EIGHTY_FOUR_DEPENDENCIES",
   accepted_dependency_modules:84,prospective_total_module_closure:85,combined_two_target_union:86,
   modules:rows.sort((a,b)=>a.module.localeCompare(b.module)),
   parent_inventory_sha256:H(parentFiles["base_import_inventory.json"]),accepted_batch_primary_sha256:H(primaryText),
   independent_acceptance_sha256:H(reviewText),old_import_compiles:0,old_import_replays:0,new_stage_objects:null};
 const sorted=Object.values(destinations).sort((a,b)=>a.path.localeCompare(b.path));
 for(const r of rows)for(const k of ["source","object"])need(destinations[ROOT+r[k]]?.sha256===r[k+"_sha256"]&&
   destinations[ROOT+r[k]]?.bytes===r[k+"_bytes"],"Exact accepted module source/object custody");
 const inputs={schema:"p196-separator-followup-actual-base-execution-inputs-v1",status:"FROZEN_ACCEPTED_IMPORTS_ONLY",
   dependency_count:84,complete_closure_count:85,combined_two_target_union:86,import_inventory_sha256:H(dump(inventory)),
   actual_cut_chain_binding_sha256:H(dump(binding)),protected_files:sorted.map(({path,sha256,bytes})=>({path,sha256,bytes})),
   inherited_original_protected_paths:Object.keys(primary.protected_inputs).length,original_restoration_rows:parent.required_paths,
   new_targets_excluded:true,old_import_compiles:0,old_proof_replays:0};
 const requirements={...parent,schema:"p196-separator-followup-exact-restoration-requirements-v1",status:"BOUND_ACTUAL_ACCEPTED_CUT_CHAIN_SOURCE_ONLY",
   accepted_dependencies:84,target_closure:85,combined_target_union:86,required_paths:sorted.length,distinct_payloads:Object.keys(contents).length,
   required_bytes:sorted.reduce((n,r)=>n+r.bytes,0),unique_bytes:Object.values(contents).reduce((n,r)=>n+r.bytes,0),
   destinations:sorted,contents,execution_inputs_sha256:H(dump(inputs)),source_preparation_commit:null,
   new_runtime_destination:ROOT+"profile_separator_followup/fixed_batch/hosted_runtime",
   original_parent_requirements_sha256:H(parentFiles["requirements.json"]),original_parent_required_paths:parent.required_paths,
   actual_accepted_cut_chain_primary_sha256:H(primaryText),actual_accepted_cut_chain_review_sha256:H(reviewText),
   new_stage_source_or_object_in_inputs:false,downloads_performed:0,restorations_performed:0,compiler_calls:0,checker_calls:0,
   old_proof_replays:0,native_queries:0,actual_new_stage_acceptance:null};
 return {files:{"base_binding.json":dump(binding),"base_import_inventory.json":dump(inventory),
   "base_execution_inputs.json":dump(inputs),"requirements.json":dump(requirements)},
   counts:{modules:84,closures:[85,85],combined_union:86,protected_paths:sorted.length,payloads:Object.keys(contents).length,
   inherited_destinations:parent.required_paths,added_destinations:sorted.length-parent.required_paths},
   status:"BOUND_ACCEPTED_BASE_SOURCE_ONLY"};
}
