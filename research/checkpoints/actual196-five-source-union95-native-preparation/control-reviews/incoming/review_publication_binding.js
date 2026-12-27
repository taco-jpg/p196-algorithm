function reviewPublicationBinding(I,H){
 const C=[],a=(name,ok)=>C.push({name,passed:!!ok}),f=I.files,pin=(x,y)=>["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",eq=(x,y)=>stable(x)===stable(y);
 const M=JSON.parse(f["CURRENT_CORE_FILE_MANIFEST.json"]),K=JSON.parse(I.bound_files["CONTROL_REVIEW_CONTRACT.json"]),oldK=JSON.parse(f["CONTROL_REVIEW_CONTRACT.json"]);
 a("actual_core_identity",I.core_metadata.sha===I.source_core&&I.core_metadata.tree.sha===I.source_tree);
 a("actual_single_parent_core",I.core_metadata.parents.length===1&&I.core_metadata.parents[0].sha===I.data_final_metadata.sha);
 a("actual_data_seal",I.data_final_metadata.parents.length===1&&I.data_final_metadata.parents[0].sha===I.data_metadata.sha);
 a("bounded115_core_delta",I.core_delta.length===115&&I.core_delta.every(x=>x.path.startsWith(I.prefix+"/"))&&I.core_delta.filter(x=>x.status==="added").length===109&&I.core_delta.filter(x=>x.status==="modified").length===6);
 a("159_current_text_reads",Object.keys(M.files).length===158&&M.total_current_text_count_including_manifest===159&&I.current_readbacks.length===159);
 a("all159_actual_leaf_bindings",I.current_readbacks.every(x=>x.binding.entry.sha===x.git_blob&&x.binding.entry.size===x.bytes&&x.binding.entry.mode==="100644"&&x.binding.entry.type==="blob"&&(x.path==="CURRENT_CORE_FILE_MANIFEST.json"||pin(x,M.files[x.path]))));
 for(const [p,s]of Object.entries(f))if(p!=="CURRENT_CORE_FILE_MANIFEST.json")a("current_complete_text:"+p,pin(H(s),M.files[p]));
 a("actual_author_final_identity",I.bound_metadata.parents.length===1&&I.bound_metadata.parents[0].sha===I.source_core);
 a("exact11_documentary_binding_delta",I.bound_delta.length===11&&I.bound_delta.filter(x=>x.status==="added").length===9&&eq(I.bound_delta.filter(x=>x.status==="modified").map(x=>x.path.slice(I.prefix.length+1)),["CONTROL_REVIEW_CONTRACT.json","READINESS.json"]));
 for(const p of ["CONTROL_REVIEW_CONTRACT.json","READINESS.json"]){const b=JSON.parse(f[p]),v=JSON.parse(I.bound_files[p]),key=p==="READINESS.json"?"reviewed_source_commit":"reviewed_commit";a("actual_bound_source:"+p,v[key]===I.source_core&&v.source_identity_binding_pending===false);v[key]=null;v.source_identity_binding_pending=true;a("exact_document_inverse:"+p,eq(v,b));}
 a("complete11_binding_reads",I.bound_readbacks.length===11&&I.bound_readbacks.every(x=>pin(H(I.bound_files[x.path]),x)&&x.binding.entry.sha===x.git_blob&&x.binding.entry.size===x.bytes));
 const controller=f["prepare_five_union95_gate.py"],start=controller.indexOf("def bind_control_review("),end=controller.indexOf("\ndef preflight(",start),body=controller.slice(start,end);
 const roles=Object.fromEntries([...body.matchAll(/^\s*"([a-z0-9_]+)": "([^"]+)"/gm)].map(x=>[x[1],x[2]]));
 a("29_exact_current_role_names",Object.keys(roles).length===29&&eq(Object.keys(roles).sort(),Object.keys(K.roles).sort()));
 for(const [role,p]of Object.entries(roles))a("current_role_pin:"+role,K.roles[role].path===I.prefix+"/"+p&&pin(H(f[p]),K.roles[role]));
 a("two_fresh_current_controls",K.controls_required===2&&K.distinct_reviewer_strings_required===true&&K.current_approval===false);
 a("no_pending_runtime_source_binding",K.reviewed_commit===I.source_core&&!K.source_identity_binding_pending&&eq(K.roles,oldK.roles));
 a("descriptor_consistent",K.target_descriptor_sha256===JSON.parse(f["TARGETS.json"]).target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+K.target_descriptor_sha256+'"'));
 a("current_author_reproduction",I.author_returned.outputs.some(x=>{const v=JSON.parse(x);return v.status==="PASS"&&v.current_runtime_checks===229&&v.generated_outputs===71&&v.reversible_frames===50&&v.roles===29&&v.input_parts===75&&v.failures===0;}));
 a("bound_author_document_checks",I.binding_author_result.checks_passed===45&&I.binding_author_result.checks_failed===0);
 return C;
}