function runner27(old,m,b,p,intakeReviewRaw,sourceReviewRaw,bindingRaw){
 const H=eval("("+load("sha256StringSource")+")"),prior=load("completion26Binding"),om=load("completion26Manifest"),op=load("accepted380ControllerPins");
 let s=old.replace(/^ACCEPTED_CONTEXT = .+$/m,"ACCEPTED_CONTEXT = __ACCEPTED_CONTEXT__").replace(/^TARGET_SCOPE = .+$/m,"TARGET_SCOPE = __TARGET_SCOPE__").replace(/^REVIEWED_TARGET_ROWS = .+$/m,"REVIEWED_TARGET_ROWS = __REVIEWED_TARGET_ROWS__");
 const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing26 runner "+a);s=s.split(a).join(String(v));};
 for(const[a,v]of[["completion25","__PRIOR_COMPLETION__"],["completion26","completion27"],["Completion26","Completion27"],["__PRIOR_COMPLETION__","completion26"],["exact380","exact394"],["accepted380","accepted394"],["CORE380","CORE394"],["core380","core394"],["reuse380","reuse394"],["Reviewed380","Reviewed394"]])rep(a,v);
 if(!Array.isArray(b.parents)||!b.parents.length)throw Error("Source parents missing");
 rep('b["parents"] == '+JSON.stringify(prior.parents),'b["parents"] == '+JSON.stringify(b.parents));
 for(const[a,v]of[
 ["Reuse exact394; check "+om.new_module_count+" pending sources and"+om.endpoint_audit_count+" endpoints.","Reuse exact394; check "+m.new_module_count+" pending sources and"+m.endpoint_audit_count+" endpoints."],
 ["ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 380,"+om.new_module_count+","+om.endpoint_audit_count,"ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 394,"+m.new_module_count+","+m.endpoint_audit_count],
 [op.original_bindings_sha256,p.original_bindings_sha256],
 ["len(direct) == "+prior.accepted_direct_dependencies,"len(direct) == "+b.accepted_direct_dependencies],
 [JSON.stringify(prior.status),JSON.stringify(b.status)],
 [JSON.stringify(prior.base_tree),JSON.stringify(b.base_tree)],
 ['b["new_registry_roots"] == '+prior.new_registry_roots+' and b["accepted_direct_dependencies"] == '+prior.accepted_direct_dependencies,'b["new_registry_roots"] == '+b.new_registry_roots+' and b["accepted_direct_dependencies"] == '+b.accepted_direct_dependencies],
 ['len(b["actual_tree_file_readbacks"]) == '+prior.frozen_file_count,'len(b["actual_tree_file_readbacks"]) == '+b.frozen_file_count],
 ['== b["frozen_utf8_bytes"] == '+prior.frozen_utf8_bytes,'== b["frozen_utf8_bytes"] == '+b.frozen_utf8_bytes],
 ['len({f["path"] for f in b["actual_tree_file_readbacks"]}) == '+prior.frozen_file_count,'len({f["path"] for f in b["actual_tree_file_readbacks"]}) == '+b.frozen_file_count],
 ["Exact"+om.endpoint_audit_count+" registry differs","Exact"+m.endpoint_audit_count+" registry differs"]
 ])rep(a,v);
 rep(JSON.stringify(JSON.parse(load("accepted380IndependentReviewRaw")).status),JSON.stringify(JSON.parse(intakeReviewRaw).status));
 rep(JSON.stringify(JSON.parse(load("completion26SourceReviewRaw")).status),JSON.stringify(JSON.parse(sourceReviewRaw).status));
 const cs={INTAKE_ADAPTER_SHA:p.adapter_sha256,INTAKE_REVIEW_SHA:H(intakeReviewRaw),SOURCE_REVIEW_SHA:H(sourceReviewRaw),MANIFEST_SHA:b.manifest_sha256,REGISTRY_SHA:b.registry_sha256,SOURCE_TREE_BINDING_SHA:H(bindingRaw),SOURCE_COMMIT:b.source_commit,SOURCE_TREE:b.actual_tree,SOURCE_PREFIX:b.source_prefix};
 for(const[k,v]of Object.entries(cs)){const re=new RegExp("^"+k+" = .+$","m");if(!v||!re.test(s))throw Error(k);s=s.replace(re,k+" = "+JSON.stringify(v));}
 for(const[k,v]of[["ACCEPTED_CONTEXT",m.accepted_context],["TARGET_SCOPE",m.scope],["REVIEWED_TARGET_ROWS",m.targets]])s=s.replace("__"+k+"__","json.loads("+JSON.stringify(JSON.stringify(v))+")");
 if(!s.includes("            and all(b[key] == 0 for key in [\"accepted_modules_selected\",\"compiler_calls\",\n                \"official_checker_calls\",\"numeric_or_cap_queries\",\"object_files_written\"])\n            and b[\"all_new_proof_checks\"] == \"PENDING\"\n            and b[\"p196_decided\"] is False"))throw Error('Current source binding schema site missing');
 s=s.replace("            and all(b[key] == 0 for key in [\"accepted_modules_selected\",\"compiler_calls\",\n                \"official_checker_calls\",\"numeric_or_cap_queries\",\"object_files_written\"])\n            and b[\"all_new_proof_checks\"] == \"PENDING\"\n            and b[\"p196_decided\"] is False","            and b[\"schema\"] == \"p196-completion27-source-immutable-tree-binding/v1\"\n            and all(b[key] == 0 for key in [\"accepted_modules_selected\",\"compiler_calls\",\n                \"checker_calls\",\"numeric_queries\",\"intake_calls\",\"accepted_object_reads\",\"accepted_proof_reruns\"])\n            and b[\"source_frozen_bytes_modified\"] is False\n            and b[\"all_selected_proof_checks\"] == \"PENDING\"\n            and b[\"math_credit\"] == \"Source/interface transport and immutable content binding only; no new proof acceptance.\"\n            and s[\"p196_decided\"] is False");
 return s;
}
