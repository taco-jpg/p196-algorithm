function runner28(old,m,b,p,intakeReviewRaw,sourceReviewRaw,bindingRaw){
 const H=eval("("+load("sha256StringSource")+")"),prior=load("completion27Binding"),om=load("completion27Manifest"),op=load("accepted394ControllerPins");
 let s=old.replace(/^ACCEPTED_CONTEXT = .+$/m,"ACCEPTED_CONTEXT = __ACCEPTED_CONTEXT__").replace(/^TARGET_SCOPE = .+$/m,"TARGET_SCOPE = __TARGET_SCOPE__").replace(/^REVIEWED_TARGET_ROWS = .+$/m,"REVIEWED_TARGET_ROWS = __REVIEWED_TARGET_ROWS__");
 const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing27 runner "+a);s=s.split(a).join(String(v));};
 for(const[a,v]of[["completion26","__PRIOR_COMPLETION__"],["completion27","completion28"],["Completion27","Completion28"],["__PRIOR_COMPLETION__","completion27"],["exact394","exact417"],["accepted394","accepted417"],["CORE394","CORE417"],["core394","core417"],["reuse394","reuse417"],["Reviewed394","Reviewed417"]])rep(a,v);
 if(!Array.isArray(b.parents)||!b.parents.length)throw Error("Source parents missing");
 rep('b["parents"] == '+JSON.stringify(prior.parents),'b["parents"] == '+JSON.stringify(b.parents));
 for(const[a,v]of[
 ["Reuse exact417; check "+om.new_module_count+" pending sources and"+om.endpoint_audit_count+" endpoints.","Reuse exact417; check "+m.new_module_count+" pending sources and"+m.endpoint_audit_count+" endpoints."],
 ["ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 394,"+om.new_module_count+","+om.endpoint_audit_count,"ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 417,"+m.new_module_count+","+m.endpoint_audit_count],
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
 rep(JSON.stringify(JSON.parse(load("accepted394IndependentReviewRaw")).status),JSON.stringify(JSON.parse(intakeReviewRaw).status));
 rep(JSON.stringify(JSON.parse(load("completion27SourceReviewRaw")).status),JSON.stringify(JSON.parse(sourceReviewRaw).status));
 const cs={INTAKE_ADAPTER_SHA:p.adapter_sha256,INTAKE_REVIEW_SHA:H(intakeReviewRaw),SOURCE_REVIEW_SHA:H(sourceReviewRaw),MANIFEST_SHA:b.manifest_sha256,REGISTRY_SHA:b.registry_sha256,SOURCE_TREE_BINDING_SHA:H(bindingRaw),SOURCE_COMMIT:b.source_commit,SOURCE_TREE:b.actual_tree,SOURCE_PREFIX:b.source_prefix};
 for(const[k,v]of Object.entries(cs)){const re=new RegExp("^"+k+" = .+$","m");if(!v||!re.test(s))throw Error(k);s=s.replace(re,k+" = "+JSON.stringify(v));}
 for(const[k,v]of[["ACCEPTED_CONTEXT",m.accepted_context],["TARGET_SCOPE",m.scope],["REVIEWED_TARGET_ROWS",m.targets]])s=s.replace("__"+k+"__","json.loads("+JSON.stringify(JSON.stringify(v))+")");
 rep("            and s[\"scope\"][\"accepted_pairs\"] == ACCEPTED_COUNT\n            and s[\"scope\"][\"new_modules\"] == NEW_MODULES\n            and s[\"scope\"][\"new_endpoint_audits\"] == NEW_ENDPOINTS","            and s[\"scope\"] == TARGET_SCOPE\n            and s[\"accepted_context\"] == ACCEPTED_CONTEXT\n            and len(s[\"source_bindings\"]) == NEW_MODULES\n            and sum(len(row[\"endpoints\"]) for row in s[\"source_bindings\"]) == NEW_ENDPOINTS");
 rep(JSON.stringify(prior.math_credit),JSON.stringify(b.math_credit));
 return s;
}
