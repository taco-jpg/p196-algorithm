function prepareRepairState(D,C,I,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),O=D["metadata/current_construction_config.json"].data;
 const pairs=["package","source_prefix","workflow_path","branch","runtime","staging","protocol","decoder_function","operations_status","compile_status","decoder_status","source_commit","source_tree","peer_commit","Root_commit"].map(k=>[O[k],C[k]]);
 pairs.push([O.source.sha256,C.source.sha256],[O.source.git_blob,C.source.git_blob]);
 if(pairs.some(x=>typeof x[0]!=="string"||typeof x[1]!=="string"))throw Error("Unbound current source/API");
 const replacements=pairs.filter(([a,b],i)=>a!==b&&pairs.findIndex(x=>x[0]===a)===i),files={};
 const s={files,config:C,old_config:O,replacements,derivations:{},parent:I.parent,failed_actual:I.failed_actual,peer_guard:I.peer_guard,Root_guard:I.Root_guard};
 const map=x=>replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 const ren=x=>typeof x==="string"?map(x):Array.isArray(x)?x.map(ren):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[map(k),ren(v)])):x;
 const put=(p,x)=>{const raw=JSON.stringify(x,null,2)+"\n";files[p]={raw,pin:H.describe(raw),existing:false};};
 const alias=(p,r)=>{if(!r?.pin)throw Error("Missing alias "+p);files[p]={pin:clone(r.pin),existing:true};if(typeof r.raw==="string")files[p].raw=r.raw;};
 ["download_bootstrap_artifacts.py","restore_runtime_portable.py","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py","reference/current_custody_inventory.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","reference/PersistentPrefix_FULL_acceptance.json","reference/PersistentPrefix_source.lean","reference/PersistentPrefix_object.olean","reference/AdaptiveThird_FULL_acceptance.json","reference/AdaptiveThird_source.lean","reference/AdaptiveThird_object.olean"].forEach(p=>alias(p,D[p]));
 alias("compile_source/"+C.name+".lean.txt",I.source);alias("compile_source/independent_source_API_review.json",I.peer);alias("reference/current_Root_source_API_review.json",I.Root);
 alias("reference/donor_operations_review.json",I.donor_operations);alias("reference/donor_decoder_review.json",I.donor_decoder);alias("reference/donor_Root_operations_adoption.json",I.donor_Root);
 for(const row of I.parent.files)alias("prepared_source/"+row.path,{pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},raw:I.parent_raws[row.path]});
 put("history/parent_source_inventory.json",I.parent);put("history/previous_failed_actual_scope.json",I.failed_actual);
 alias("history/previous_operations_manifest.json",D["source_manifest.json"]);alias("history/previous_operations_request.json",D["review_request.json"]);
 const inv=ren(clone(D["reference/accepted_source_inventory.json"].data));
 Object.assign(inv,{source_bytes:C.source.bytes,source_sha256:C.source.sha256,source_review_commit:C.peer_commit,Root_source_API_commit:C.Root_commit,target_source_commit:C.source_commit,current_Root_readiness:C.Root,source_unchanged:false,material_source_edits:19,changed_proof_bodies:2,accepted_source_object_pairs_unchanged:true});
 put("reference/accepted_source_inventory.json",inv);
 const ri=ren(clone(D["compile_source/harness/import_inventory.json"].data));
 Object.assign(ri,{source_bytes:C.source.bytes,source_sha256:C.source.sha256,source_inventory_sha256:files["reference/accepted_source_inventory.json"].pin.sha256,modules:clone(inv.modules)});put("compile_source/harness/import_inventory.json",ri);
 const receipt=ren(clone(D["accepted_imports.json"].data));receipt.source_inventory_sha256=files["reference/accepted_source_inventory.json"].pin.sha256;put("accepted_imports.json",receipt);
 const ep=ren(clone(D["compile_source/harness/endpoint_plan.json"].data));Object.assign(ep,{source:C.source,source_bytes:C.source.bytes,source_sha256:C.source.sha256});put("compile_source/harness/endpoint_plan.json",ep);
 s.imports=inv.modules;return s;
}
