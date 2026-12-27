function prepareConcrete21Requirements(c,files,api,donor,physical,h){
 if(!api||!api.raw||!api.pin||!api.commit)throw Error("Genuine Root source/API record required");
 const root="/workspace/scratch/41adaf5a294f/",D=c.runtime_directory,old=JSON.parse(donor["requirements.json"].raw),all={...files,"compile_source/independent_source_API_review.json":api};
 const runtime=old.destinations.filter(r=>old.contents[r.content_key].kind==="runtime_manifest_field");
 if(runtime.length!==2)throw Error("Two exact runtime locators required");
 const paths=[
 ["accepted_imports.json","accepted_imports.json"],["compile_source/independent_source_API_review.json","source_api_review.json"],
 ["compile_source/"+c.name+".lean.txt","reviewed_input/"+c.name+".lean.txt"],
 ["compile_source/harness/import_inventory.json","accepted_dependencies/import_inventory.json"],
 ["accepted_dependency_projection.json","accepted_dependencies/projection.json"],
 ["reference/accepted_Mixed/import_inventory.json","accepted_dependencies/accepted_Mixed_inventory.json"],
 ["reference/accepted_Mixed/requirements.json","accepted_dependencies/accepted_Mixed_requirements.json"],
 ["reference/accepted_Mixed/Root_FULL.json","accepted_dependencies/accepted_Mixed_Root_FULL.json"],
 ["reference/accepted_Mixed/compile_receipt.json","accepted_dependencies/accepted_Mixed_compile_receipt.json"],
 ["reference/accepted_Mixed/compiled_only_report.json","accepted_dependencies/accepted_Mixed_compiled_report.json"],
 ["compile_source/harness/endpoint_plan.json","accepted_dependencies/endpoint_plan.json"]];
 const evidence=paths.map(([package_path,relative])=>({package_path,destination:D+"/"+relative,...all[package_path].pin}));
 const destinations=physical.map(x=>x.destination),contents={};
 for(const x of physical)contents[x.destination.content_key]=x.locator;
 for(const r of runtime){destinations.push(r);contents[r.content_key]=old.contents[r.content_key];}
 for(const e of evidence){destinations.push({path:root+e.destination,sha256:e.sha256,bytes:e.bytes,content_key:e.sha256});if(!contents[e.sha256])contents[e.sha256]={destination:e.destination,bytes:e.bytes,sha256:e.sha256,kind:"git_blob",blob:e.git_blob,repository:"taco-jpg/p196-algorithm",origin:"EXACT_CURRENT_CHECKOUT_METADATA"};}
 const requirements={schema:"p196-"+c.schema_stem+"-restoration-requirements-v1",status:"BOUND_EXACT_ACCEPTED_IMPORTS",workspace_root:root.slice(0,-1),compile_preparation_commit:c.source_commit,accepted_dependencies:19,required_dependencies:19,pending_full_dependencies:0,target_closure:20,required_paths:destinations.length,distinct_payloads:Object.keys(contents).length,required_bytes:destinations.reduce((n,r)=>n+r.bytes,0),unique_bytes:Object.values(contents).reduce((n,r)=>n+r.bytes,0),destinations,contents,artifacts:old.artifacts,runtime:old.runtime,new_runtime_destination:root+D+"/hosted_runtime",source_api_review_pending:false,source_api_review_sha256:api.pin.sha256,source_Root_API_adoption_sha256:api.pin.sha256,original_accepted_source_object_pairs_unchanged:true,selected_accepted_import_pairs:19,selected_physical_import_paths:38,new_target_object_in_inputs:false,unrelated_prior_proof_artifacts_restored:false,source_only:true,execution_authorized:false,compiler_calls:0,checker_calls:0,old_import_compiles:0,old_proof_replays:0,downloads_performed:0,restorations_performed:0};
 return {requirements,evidence,runtime_destinations:runtime};
}
