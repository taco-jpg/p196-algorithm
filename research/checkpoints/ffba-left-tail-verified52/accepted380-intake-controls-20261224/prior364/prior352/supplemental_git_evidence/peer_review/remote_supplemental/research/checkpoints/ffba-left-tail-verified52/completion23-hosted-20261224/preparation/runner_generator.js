function runner23(old,m,b,p,intakeReviewRaw,sourceReviewRaw,bindingRaw) {
 const H=eval("("+load("sha256StringSource")+")"),prior=JSON.parse(load("completion22BindingRaw")),op=load("accepted328ControllerPins");
 let s=old.replace(/^ACCEPTED_CONTEXT = .+$/m,"ACCEPTED_CONTEXT = __ACCEPTED_CONTEXT__").replace(/^TARGET_SCOPE = .+$/m,"TARGET_SCOPE = __TARGET_SCOPE__").replace(/^REVIEWED_TARGET_ROWS = .+$/m,"REVIEWED_TARGET_ROWS = __REVIEWED_TARGET_ROWS__");
 const rep=(a,v)=>{if(!s.includes(a))throw Error("Missing22 runner "+a);s=s.split(a).join(String(v));};
 for(const [a,v] of [["completion21","__PRIOR_COMPLETION__"],["completion22","completion23"],["Completion22","Completion23"],["__PRIOR_COMPLETION__","completion22"],["exact328","exact337"],["accepted328","accepted337"],["CORE328","CORE337"],["core328","core337"],["reuse328","reuse337"],["Reviewed328","Reviewed337"]])rep(a,v);
 if(!Array.isArray(b.parents)||!b.parents.length)throw Error("Source parents missing");
 rep('b["parents"] == '+JSON.stringify(prior.parents),'b["parents"] == '+JSON.stringify(b.parents));
 for(const[a,v]of[
 ["Reuse exact337; check 25 pending sources and57 endpoints.","Reuse exact337; check "+m.new_module_count+" pending sources and"+m.endpoint_audit_count+" endpoints."],
 ["ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 328,25,57","ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 337,"+m.new_module_count+","+m.endpoint_audit_count],
 [op.original_bindings_sha256,p.original_bindings_sha256],
 ["len(direct) == 30","len(direct) == "+b.accepted_direct_dependencies],
 [JSON.stringify(prior.status),JSON.stringify(b.status)],
 [JSON.stringify(prior.base_tree),JSON.stringify(b.base_tree)],
 ['b["new_registry_roots"] == 7 and b["accepted_direct_dependencies"] == 30','b["new_registry_roots"] == '+b.new_registry_roots+' and b["accepted_direct_dependencies"] == '+b.accepted_direct_dependencies],
 ['len(b["actual_tree_file_readbacks"]) == 121','len(b["actual_tree_file_readbacks"]) == '+b.frozen_file_count],
 ['== b["frozen_utf8_bytes"] == 1079639','== b["frozen_utf8_bytes"] == '+b.frozen_utf8_bytes],
 ['len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 121','len({f["path"] for f in b["actual_tree_file_readbacks"]}) == '+b.frozen_file_count],
 ["Exact57 registry differs","Exact"+m.endpoint_audit_count+" registry differs"]
 ])rep(a,v);
 rep(JSON.stringify(JSON.parse(load("accepted328IndependentReviewRaw")).status),JSON.stringify(JSON.parse(intakeReviewRaw).status));
 rep(JSON.stringify(JSON.parse(load("completion22SourceReviewRaw")).status),JSON.stringify(JSON.parse(sourceReviewRaw).status));
 const cs={INTAKE_ADAPTER_SHA:p.adapter_sha256,INTAKE_REVIEW_SHA:H(intakeReviewRaw),SOURCE_REVIEW_SHA:H(sourceReviewRaw),MANIFEST_SHA:b.manifest_sha256,REGISTRY_SHA:b.registry_sha256,SOURCE_TREE_BINDING_SHA:H(bindingRaw),SOURCE_COMMIT:b.source_commit,SOURCE_TREE:b.actual_tree,SOURCE_PREFIX:b.source_prefix};
 for(const[k,v]of Object.entries(cs)){const re=new RegExp("^"+k+" = .+$","m");if(!v||!re.test(s))throw Error(k);s=s.replace(re,k+" = "+JSON.stringify(v));}
 for(const[k,v]of[["ACCEPTED_CONTEXT",m.accepted_context],["TARGET_SCOPE",m.scope],["REVIEWED_TARGET_ROWS",m.targets]])s=s.replace("__"+k+"__","json.loads("+JSON.stringify(JSON.stringify(v))+")");
 return s;
}
