function buildInitialData(D,I,sourceTree,H) {
 const oldPackage="reproduction/actual196_saved_table_residue_potential_41ada/hosted_first_compile";
 const packagePath="reproduction/actual196_saved_table_residue_potential_41ada/canonical_table_bridge/hosted_first_compile";
 const sourcePrefix="reproduction/actual196_saved_table_residue_potential_41ada/canonical_table_bridge/source_preparation_0001";
 const sourceCommit="2afc447ad839002e2111a5cceb61e949bf44ee43";
 const RootCommit="7cc0e9881903a2168b7b76e83b98f29894962674";
 const R="/workspace/scratch/41adaf5a294f", runtime=R+"/saved_table_canonical_path_0001/first_compile";
 const names=[ [oldPackage,packagePath],["SavedTableResiduePotential0001","SavedTableCanonicalPath0001"],["saved_table_residue_potential_0001","saved_table_canonical_path_0001"],["saved-table-residue-potential-0001","saved-table-canonical-path-0001"],["SAVED_TABLE_RESIDUE_POTENTIAL_0001","SAVED_TABLE_CANONICAL_PATH_0001"]];
 const rename=s=>names.reduce((v,[a,b])=>v.split(a).join(b),s);
 const clone=x=>JSON.parse(JSON.stringify(x));
 const ren=x=>JSON.parse(rename(JSON.stringify(x)));
 const source=I["source_reference/SavedTableCanonicalPath0001.lean"].pin;
 const api=I["Root_source_API_review.json"],full=I["Residue_Root_FULL.json"],peer=I["Residue_independent_actual_review.json"];
 const ns="Agent104.DFASafety.NativeRefinements.SavedTableCanonicalPath0001";
 const module="P196.FoldedDFAMonitor.NativeRefinements.SavedTableCanonicalPath0001";
 const ep=["saved_edges_are_canonical","saved_terminals_are_canonical","completed_path_canonical","completed_path_mod9_canonical"].map(x=>ns+"."+x);
 const S={schema:"canonical-bridge-construction-state-v1",package:packagePath,sourcePrefix,sourceCommit,RootCommit,runtime,source,module,ns,ep,names,raws:{},aliases:{},derivations:{},history:[],counts:null};
 function putRaw(path,raw,origin="NEW_CURRENT_SOURCE_OR_METADATA"){S.raws[path]={raw,pin:H.pinText(raw),origin};}
 function put(path,v){putRaw(path,JSON.stringify(v,null,2)+"\n");}
 function alias(path,input){S.raws[path]={...input,origin:"EXACT_ACCEPTED_RAW_ADOPTED_WITHOUT_REPLAY"};}
 alias("compile_source/SavedTableCanonicalPath0001.lean.txt",I["source_reference/SavedTableCanonicalPath0001.lean"]);
 alias("compile_source/independent_source_API_review.json",api);
 alias("reference/current_Root_source_API_review.json",api);
 alias("compile_source/independent_Lean_API_evidence.json",I["source_API_evidence.json"]);
 alias("reference/residue_root_full_acceptance.json",full);
 alias("reference/residue_independent_actual_review.json",peer);
 for (const path of ["accepted_imports.json","reference/current_custody_inventory.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"]) alias(path,D[path]);
 alias("download_bootstrap_artifacts.py",D["helpers/download_bootstrap_artifacts.py"]);
 alias("restore_runtime_portable.py",D["helpers/restore_runtime_portable.py"]);
 const base=clone(D["compile_source/harness/import_inventory.json"].value.modules);
 const rel="anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/NativeRefinements/SavedTableResiduePotential0001";
 const residue={direct_p196_imports:["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"],module:full.value.module,
   source:rel+".lean",source_bytes:full.value.source.bytes,source_sha256:full.value.source.sha256,source_git_blob:full.value.source.git_blob,
   object:rel+".olean",object_bytes:full.value.object.bytes,object_sha256:full.value.object.sha256,object_git_blob:full.value.object.git_blob};
 S.modules=[...base,residue];
 const inv=ren(D["reference/accepted_source_inventory.json"].value);
 Object.assign(inv,{module,source_sha256:source.sha256,source_bytes:source.bytes,direct_p196_imports:[residue.module],
  accepted_import_module_count:14,pending_import_module_count:0,target_closure_module_count:15,modules:S.modules,
  origin:"Thirteen accepted Core module rows unchanged plus the exact newly FULL-accepted Residue module.",
  donor_source_inventory:{commit:"99ea2f856167ff5b5744c20fc12e7b39f6968a49",...D["reference/accepted_source_inventory.json"].pin},
  source_review_commit:sourceCommit,Root_source_API_commit:RootCommit,source_API_evidence_commit:sourceCommit,
  residue_FULL:{commit:"2373d53476c735941d79b3a6795c1d7b9c4d4098",...full.pin},
  historical_source_API_pending_slot_resolved_by_this_FULL:true});
 put("reference/accepted_source_inventory.json",inv);
 const req=ren(D["requirements.json"].value);
 const original=D["requirements.json"].value;
 req.compile_preparation_commit=sourceCommit;req.accepted_dependencies=14;req.target_closure=15;
 req.destinations=clone(original.destinations.slice(0,28));req.contents={};
 for (const row of req.destinations) req.contents[row.content_key]=clone(original.contents[row.content_key]);
 const pairs=[
  ["accepted_imports.json","accepted_imports.json"],
  ["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],
  ["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],
  ["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],
  ["source_api_review.json","compile_source/independent_source_API_review.json"],
  ["source_api_evidence.json","compile_source/independent_Lean_API_evidence.json"],
  ["source_Root_API_review.json","reference/current_Root_source_API_review.json"],
  ["reviewed_input/SavedTableCanonicalPath0001.lean.txt","compile_source/SavedTableCanonicalPath0001.lean.txt"],
  ["accepted_dependencies/residue_root_full_acceptance.json","reference/residue_root_full_acceptance.json"],
  ["accepted_dependencies/residue_independent_actual_review.json","reference/residue_independent_actual_review.json"]];
 function add(path,pin,packagePath,commit) {
  req.destinations.push({path,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256});
  req.contents[pin.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:pin.git_blob,
    bytes:pin.bytes,sha256:pin.sha256,origin:"EXACT_CURRENT_OR_ACCEPTED_IMMUTABLE_INPUT",package_path:packagePath,commit};
 }
 for (const role of ["source","object"]) add(R+"/"+residue[role],full.value[role],"reference/residue_"+role+(role==="source"?".lean":".olean"),"2373d53476c735941d79b3a6795c1d7b9c4d4098");
 for (const [dest,path] of pairs) add(runtime+"/"+dest,S.raws[path].pin,path,path.includes("residue")?"2373d53476c735941d79b3a6795c1d7b9c4d4098":sourceCommit);
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
 req.required_bytes=req.destinations.reduce((a,x)=>a+x.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((a,x)=>a+x.bytes,0);
 delete req.exact_13_accepted_import_pairs;
 Object.assign(req,{exact_14_accepted_import_pairs:true,base_13_accepted_import_pairs_unchanged:true,
  restored_base_import_receipt_remains_13_modules_14_historical_closure:true,current_source_API_roles_alias_one_exact_Root_record:true,
  new_accepted_module_count:1,new_accepted_module_FULL_commit:"2373d53476c735941d79b3a6795c1d7b9c4d4098",
  replaced_target_specific_evidence_count:4,new_independent_API_evidence_paths:1});
 put("requirements.json",req);S.evidence_pairs=pairs;
 const entries=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 S.checkout_entries=entries;S.counts={imports:14,closure:15,restore:req.required_paths,locators:req.distinct_payloads,
 compile:req.required_paths+1,official:req.required_paths+23,checkout:entries.length,
 checkout_bytes:entries.reduce((s,x)=>s+x.bytes,0),checkout_max:Math.max(...entries.map(x=>x.bytes)),parent_source_files:sourceTree.filter(x=>x.type==="blob").length};
 for (const row of entries) S.aliases["checkout_payloads/"+row.sha256]={git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256};
 S.aliases["reference/residue_source.lean"]={...full.value.source};
 S.aliases["reference/residue_object.olean"]={...full.value.object};
 const current=ren(D["compile_source/harness/import_inventory.json"].value);
 Object.assign(current,{module,source_sha256:source.sha256,source_bytes:source.bytes,accepted_dependency_modules:14,
 required_dependency_modules:14,prospective_total_module_closure:15,modules:S.modules,direct_p196_imports:[residue.module],
 source_inventory_sha256:S.raws["reference/accepted_source_inventory.json"].pin.sha256});
 put("compile_source/harness/import_inventory.json",current);
 const inputs=ren(D["compile_source/harness/execution_inputs.json"].value);
 Object.assign(inputs,{module,source_sha256:source.sha256,source_bytes:source.bytes,dependency_count:14,complete_closure_count:15,
 import_inventory_sha256:S.raws["compile_source/harness/import_inventory.json"].pin.sha256,
 requirements_sha256:S.raws["requirements.json"].pin.sha256,protected_files:req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}))});
 put("compile_source/harness/execution_inputs.json",inputs);
 const eps=ren(D["compile_source/harness/endpoint_plan.json"].value);
 Object.assign(eps,{module,namespace:ns,endpoint_count:4,source,endpoints:ep.map(q=>({name:q.split(".").at(-1),qualified_name:q,compiled:false,official_audited:false}))});
 put("compile_source/harness/endpoint_plan.json",eps);
 const manifestRows=I["source_parent_manifest.json"].value.files;
 const map=new Map(manifestRows.map(x=>[x.path,x]));
 map.set("source_manifest.json",{path:"source_manifest.json",...I["source_parent_manifest.json"].pin});
 map.set("review_request.json",{path:"review_request.json",...I["source_reference/review_request.json"].pin});
 const parents=sourceTree.filter(x=>x.type==="blob").map(x=>{const y=map.get(x.path);if(!y||y.git_blob!==x.sha||y.bytes!==x.size)throw Error("Missing exact parent identity "+x.path);return {path:x.path,bytes:y.bytes,sha256:y.sha256,git_blob:y.git_blob};});
 put("history/parent_source_inventory.json",{schema:"p196-current-parent-source-inventory-v1",commit:sourceCommit,prefix:sourcePrefix,
 files:parents,file_count:parents.length,owned_tree:"149dc928d6b23cbce3802a202ee4481deeaf97a1",source_snapshot_only:true});
 const shape=ren(D["expected_official_protection_shape.json"].value);
 Object.assign(shape,{module,original_fixed_files:inputs.protected_files,original_fixed_paths:inputs.protected_files,
 original_fixed_count:req.required_paths,expected_complete_count:req.required_paths+23});
 put("expected_official_protection_shape.json",shape);
 return S;
}