function checkNextEightBinding(input,out,bound,core,files,H){
 const checks=[],add=(id,v)=>checks.push({id,pass:!!v}),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),contract=JSON.parse(files["CONTROL_REVIEW_CONTRACT.json"]);
 add("actual core metadata identity",core.sha==="a29933ff421ee4ba7b4a0bf741cd5237b72789d8"&&core.tree.sha==="db4a672032a09ef5564178fe81385cdaa67f572e");
 add("actual sole DATA binding parent",core.parents.length===1&&core.parents[0].sha===input.data_binding);
 add("current contract binds actual source",contract.reviewed_commit===core.sha&&contract.source_identity_binding_pending===false);
 add("only three documentary contract fields",eq(Object.keys(contract).filter(k=>!eq(contract[k],out.contract[k])).sort(),["review_requirements","reviewed_commit","source_identity_binding_pending"].sort()));
 add("current48 role identity",Object.keys(contract.roles).length===48&&eq(contract.roles,out.contract.roles));
 for(const[k,p]of Object.entries(contract.roles)){const n=p.path.slice(input.prefix.length+1);add("bound role "+k,typeof files[n]==="string"&&eq(H(files[n]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 let forward=bound.before_contract,inverse=bound.after_contract;
 for(const f of bound.frames){add("unique forward "+f.field,forward.split(f.before).length-1===1);forward=forward.replace(f.before,f.after);}
 for(const f of [...bound.frames].reverse()){add("unique inverse "+f.field,inverse.split(f.after).length-1===1);inverse=inverse.replace(f.after,f.before);}
 add("whole contract forward and inverse",forward===bound.after_contract&&inverse===bound.before_contract);
 add("bound complete contract body",files["CONTROL_REVIEW_CONTRACT.json"]===bound.after_contract);
 add("all source-core outputs retained",Object.entries(out.files).every(([n,t])=>n==="CONTROL_REVIEW_CONTRACT.json"||files[n]===t));
 add("all68 collection controls supplied",out.control_files.length===68&&out.control_files.every(n=>typeof files[n]==="string"));
 add("all59 executable inputs supplied",out.executable_files.length===59&&out.executable_files.every(n=>typeof files[n]==="string"));
 add("four previously missing top-level documents supplied",["AUTHOR_CHECKS.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","CHECKPOINT.md"].every(n=>typeof files[n]==="string"));
 const readiness=JSON.parse(files["READINESS.json"]),s=JSON.parse(files["scope.json"]);
 add("ready fixed8 full11 old114 stages24 DAG122",readiness.new_module_count===8&&readiness.new_endpoint_count===11&&readiness.old_module_count===114&&readiness.new_native_stages===24&&readiness.dag_node_count===122);
 add("scope inactive and four unresolved identities",s.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s[k]===null));
 add("no prepared approval or activation",contract.current_approval===null&&contract.future_activation_base===null&&readiness.current_root_control===null&&readiness.current_independent_control===null&&readiness.activation_base===null);
 add("current exact instructions",contract.review_requirements.join("\n").includes("all58 reversible frames,48 current roles")&&contract.review_requirements.join("\n").includes("Check346 exact cache addresses from57 actual API origins and36 opaque leaves")&&contract.review_requirements.join("\n").includes("Accepted174 is included"));
 add("stale instructions removed",!contract.review_requirements.some(x=>/all51|34 current roles|Check254|selected5\/full8\/15|Accepted174 and unused/.test(x)));
 const r=JSON.parse(files["RESTORATION_CONTRACT.json"]);
 add("seven exact phase boundaries",eq(r.phases.map(p=>[p.complete_provider_count,p.complete_source_object_files]),[[91,182],[94,188],[98,196],[104,208],[110,220],[111,222],[114,228]]));
 add("literal174 local94 certificate and one-row merge",r.phases[5].local_input_provider_count===94&&r.phases[5].local_input_source_object_files===188&&r.phases[5].local_result_provider_count===95&&r.phases[5].added_provider_count===1&&r.phases[5].added_source_object_files===2);
 add("Prefix key trace and exact Physical portable count",r.prefix_original_key_and_trace_preserved&&r.physical_original_inventory_count===47&&r.physical_portable_inventory_count===43&&r.no_foundation_substitution);
 add("v0 comparison basis explicit",files["CHECKPOINT.md"].includes("current81fc with the already-current source intake81fc")&&files["CHECKPOINT.md"].includes("first22167 bytes plus the exact290-byte"));
 add("source core48 role count unchanged",contract.new_module_count===8&&contract.new_endpoint_count===11&&contract.old_module_count===114&&contract.new_native_stages===24&&contract.target_descriptor_sha256===out.contract.target_descriptor_sha256);
 return {schema:"p196-next-eight-runtime-documentary-binding-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source_core:core.sha,qualification:"Documentary binding checks only. Current runtime author446 and metadata models27 are separate; no native or original action."};
}
