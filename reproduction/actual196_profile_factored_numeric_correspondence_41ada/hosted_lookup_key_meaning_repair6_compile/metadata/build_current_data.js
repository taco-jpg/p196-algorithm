return function buildData(U,H,load,store){
 const {C,raw,old,put,alias,history,pin,inherited}=U;
 const source=pin(raw("source")), api=pin(raw("api")), failure=load("R6:currentFailure");
 const root="/workspace/scratch/41adaf5a294f/profile_factored_numeric_correspondence/lookup_key_meaning_repair6_compile/";
 const rows=[
 ["source_api_review.json","selector_repair6_evidence/source_API_review.json","api"],
 ["selector_repair6_evidence/root_source_API_adoption.json","selector_repair6_evidence/root_source_API_adoption.json","rootAPI"],
 ["selector_repair6_evidence/source/review_request.json","selector_repair6_evidence/source/review_request.json","source_request"],
 ["selector_repair6_evidence/source/source_preparation.json","selector_repair6_evidence/source/source_preparation.json","source_prep"],
 ["selector_repair6_evidence/source/exact_source_changes.json","selector_repair6_evidence/source/exact_source_changes.json","source_delta"],
 ["selector_repair6_evidence/independent_failure_review.json","selector_repair6_evidence/independent_failure_review.json","failurePeer"],
 ["selector_repair6_evidence/root_failure_adoption.json","selector_repair6_evidence/root_failure_adoption.json","failureRoot"],
 ["selector_repair6_evidence/root_failure_verification.json","selector_repair6_evidence/root_failure_verification.json","failurePrimary"],
 ["selector_repair6_evidence/previous_source.lean.snapshot","selector_repair6_evidence/source/previous_source.lean.txt","previous_source"],
 ["selector_repair6_evidence/previous_record_projection.json","selector_repair6_evidence/previous_record_projection.json","failureProjection"]];
 const extra=rows.map(([suffix,path,key])=>({destination:root+suffix,package:alias(path,key),raw_key:key,origin:load("R6:origin:"+key)}));
 for(const [path,key]of [["compile_source/ProfileFactoredNumericCorrespondence.lean.txt","source"],["compile_source/independent_lookup_repair_source_API_review.json","api"],["history/independent_source_api_review.json","api"],["selector_repair6_evidence/source/ProfileFactoredNumericCorrespondence.lean.txt","source"],["accepted_donor/repair5_operations_review.json","acceptedOps"],["accepted_donor/repair5_decoder_review.json","acceptedDecoder"]]){if((load("R6:aliases")||{})[path])history(path);alias(path,key);}
 const req=JSON.parse(old("requirements.json"));
 history("requirements.json");
 for(const r of extra){const d=r.package,p=r.origin; if(req.destinations.some(x=>x.path===r.destination))throw Error("duplicate destination");
 req.destinations.push({path:r.destination,sha256:d.sha256,bytes:d.bytes,content_key:d.sha256});
 const c={kind:"git_blob",repository:C.repo,commit:p.commit,path:p.path,blob:d.git_blob,sha256:d.sha256,bytes:d.bytes};
 if(req.contents[d.sha256]&&JSON.stringify(req.contents[d.sha256])!==JSON.stringify(c))throw Error("conflicting locator");
 req.contents[d.sha256]=c;}
 req.destinations.sort((a,b)=>a.path.localeCompare(b.path));
 Object.assign(req,{compile_preparation_commit:C.source,repair_index:6,material_source_repair_index:6,lookup_key_meaning_repair_index:6,
 new_runtime_destination:root+"hosted_runtime",new_resource_repair_source_review:api,new_resource_repair_evidence_alias_count:extra.length,
 previous_checkout_requirements_sha256:pin(old("requirements.json")).sha256,previous_checkout_destinations_preserved:2461,previous_checkout_payload_locators_preserved:1485,
 additional_lookup_repair_evidence_destinations:extra.length,inherited_metadata_scope:inherited("requirements.json"),
 current_previous_failure:failure,original_2461_destinations_and_1485_payloads_unchanged:true,
 required_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,
 required_bytes:req.destinations.reduce((n,x)=>n+x.bytes,0),unique_bytes:Object.values(req.contents).reduce((n,x)=>n+x.bytes,0),
 current_source_compiler_calls:0,new_source_compiler_calls:0,old_source_retry:false,original_intakes_closed:true});
 put("requirements.json",req);
 const inv=JSON.parse(old("compile_source/harness/import_inventory.json"));history("compile_source/harness/import_inventory.json");
 Object.assign(inv,{source_sha256:source.sha256,source_bytes:source.bytes,source_commit:C.source,repair_index:6,lookup_key_meaning_repair_index:6,
 resource_repair_source_review_sha256:api.sha256,current_source_API_review_sha256:api.sha256,current_previous_failure:failure,
 inherited_metadata_scope:inherited("compile_source/harness/import_inventory.json")});
 put("compile_source/harness/import_inventory.json",inv);
 const inp=JSON.parse(old("compile_source/harness/execution_inputs.json"));history("compile_source/harness/execution_inputs.json");
 for(const r of extra)inp.protected_files.push({path:r.destination,sha256:r.package.sha256,bytes:r.package.bytes});
 inp.protected_files.sort((a,b)=>a.path.localeCompare(b.path));
 Object.assign(inp,{source_sha256:source.sha256,import_inventory_sha256:U.desc("compile_source/harness/import_inventory.json").sha256,
 requirements_sha256:U.desc("requirements.json").sha256,resource_repair_source_review_sha256:api.sha256,
 repair_index:6,lookup_key_meaning_repair_index:6,current_previous_failure:failure,original_2461_inputs_unchanged:true,
 inherited_metadata_scope:inherited("compile_source/harness/execution_inputs.json")});
 put("compile_source/harness/execution_inputs.json",inp);
 const map=new Map();
 function add(c){if(!c||c.kind!=="git_blob")throw Error("unsupported checkout carrier");const x={sha256:c.sha256,git_blob:c.blob,bytes:c.bytes};if(map.has(x.sha256)&&JSON.stringify(map.get(x.sha256))!==JSON.stringify(x))throw Error("checkout conflict");map.set(x.sha256,x);}
 for(const c of Object.values(req.contents)){if(c.kind==="git_blob")add(c);else if(["gzip_decode","zip_member","base64_zip_member"].includes(c.kind))add(c.carrier);}
 const entries=[...map.values()].sort((a,b)=>a.sha256.localeCompare(b.sha256));
 const body=entries.flatMap(x=>H.utf8Bytes("100644 "+x.sha256+"\0").concat(x.git_blob.match(/../g).map(h=>parseInt(h,16))));
 const tree=H.sha1Bytes(H.utf8Bytes("tree "+body.length+"\0").concat(body));
 const ix=JSON.parse(old("checkout_payload_index.json"));history("checkout_payload_index.json");
 Object.assign(ix,{entries,count:entries.length,total_bytes:entries.reduce((n,x)=>n+x.bytes,0),maximum_payload_bytes:Math.max(...entries.map(x=>x.bytes)),
 checkout_tree:tree,source_requirements_sha256:U.desc("requirements.json").sha256,source_requirements_git_blob:U.desc("requirements.json").git_blob,
 material_source_repair_index:6,lookup_key_meaning_repair_index:6,inherited_metadata_scope:inherited("checkout_payload_index.json")});
 store("R6:checkoutComputed",{tree,count:entries.length,total:entries.reduce((n,x)=>n+x.bytes,0),max:Math.max(...entries.map(x=>x.bytes))});
 put("checkout_payload_index.json",ix);
 const a=load("R6:aliases");
 for(const x of entries)if(!a["checkout_payloads/"+x.sha256])a["checkout_payloads/"+x.sha256]={path:"checkout_payloads/"+x.sha256,...x,origin_commit:req.contents[x.sha256]?.commit||C.donor,origin_path:req.contents[x.sha256]?.path||"checkout_payloads/"+x.sha256,role:"EXACT_EXISTING_GIT_BLOB_CHECKOUT_ALIAS"};
 store("R6:aliases",a);store("R6:addedProtections",extra);
 return {paths:req.required_paths,payloads:req.distinct_payloads,protections:req.required_paths+1,checkout:load("R6:checkoutComputed"),newEvidence:extra.length};
};