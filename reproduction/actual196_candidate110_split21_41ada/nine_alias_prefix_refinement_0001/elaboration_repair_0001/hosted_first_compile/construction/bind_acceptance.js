function bindRepairAcceptance(s,D,I,H){
 const C=s.config,f=s.files,clone=x=>JSON.parse(JSON.stringify(x));
 const map=x=>s.replacements.reduce((v,[a,b])=>v.split(a).join(b),x),ren=x=>typeof x==="string"?map(x):Array.isArray(x)?x.map(ren):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[map(k),ren(v)])):x;
 const put=(p,x)=>{const raw=JSON.stringify(x,null,2)+"\n";f[p]={raw,pin:H.describe(raw),existing:false};};
 const short=p=>({path:p,bytes:f[p].pin.bytes,sha256:f[p].pin.sha256});
 const co=clone(D["acceptance_contracts.json"].data);
 co.source_api={required_status:C.source_API_status,required_subject_commit:C.source_commit,target_selector:"$",actual_review:short("compile_source/independent_source_API_review.json"),required_fields:clone(I.peer_required)};
 co.Root_source_api={accepted_commit:C.Root_commit,actual_review:short("reference/current_Root_source_API_review.json"),required_fields:clone(I.Root_required)};
 co.source_inventory=short("reference/accepted_source_inventory.json");co.single_source_API_authority={authority_count:2,aliases_one_exact_record:false,second_reviewer_claimed:true};put("acceptance_contracts.json",co);
 const dep=ren(clone(D["dependency_binding.json"].data));
 Object.assign(dep,{source_bytes:C.source.bytes,source_sha256:C.source.sha256,source_api_review:short("compile_source/independent_source_API_review.json"),Root_source_api_review:short("reference/current_Root_source_API_review.json"),Root_source_API_commit:C.Root_commit,protected_paths:C.restoration_paths,distinct_payloads:C.distinct_payloads,original_source_inventory_sha256:f["reference/accepted_source_inventory.json"].pin.sha256,runtime_inventory_sha256:f["compile_source/harness/import_inventory.json"].pin.sha256,accepted_import_receipt_sha256:f["accepted_imports.json"].pin.sha256});put("dependency_binding.json",dep);
 C.source_API={commit:C.peer_commit,record:C.peer,selector:"$",current_checks:I.peer_checks,replayed:0};C.Root_source_API={commit:C.Root_commit,record:C.Root,selector:"$",current_checks:I.Root_checks,replayed:0};
 C.reviewed_donor={commit:C.donor_commit,prefix:C.donor_package,manifest:D["source_manifest.json"].pin,peer_commit:C.donor_peer_commit,operations:I.donor_operations.pin,decoder:I.donor_decoder.pin,Root_commit:I.donor_Root_commit,Root_record:I.donor_Root.pin,retained_current_checks:2179,retained_Root_checks:212,replayed:0};
 delete C.source_independent_preparation_only;delete C.source_API_roles.acceptance_pending;
 put("inputs/first_compile_prerequisites.json",{schema:"p196.nine_alias.repair1.first_compile_prerequisites.v1",source_commit:C.source_commit,source:C.source,source_API:C.source_API,Root_source_API:C.Root_source_API,accepted_dependencies:15,target_closure:16,Prefix_FULL:{commit:C.Prefix_FULL_commit,record:f["reference/PersistentPrefix_FULL_acceptance.json"].pin},Adaptive_FULL:{commit:C.Adaptive_FULL_commit,record:f["reference/AdaptiveThird_FULL_acceptance.json"].pin},pending_dependencies:0,accepted_source_inventory:short("reference/accepted_source_inventory.json"),actual:C.actual,source_status:"UNCOMPILED",source_only:true,old_checks_replayed:0});
 return s;
}
