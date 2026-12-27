function verifyRoutingBinding(C,X,O,H){
 const checks=[],add=(n,p)=>checks.push({name:n,pass:!!p}),P=s=>JSON.parse(s),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),M=X.metadata;
 const beforeContract=P(C["CONTROL_REVIEW_CONTRACT.json"]),afterContract=P(O["CONTROL_REVIEW_CONTRACT.json"]);
 add("actual core tree and sole requested parent",M.tree.sha===X.expected_tree&&M.parents.length===1&&M.parents[0].sha===X.preparation.base);
 for(const r of X.core_inputs)add("complete immutable core binding input "+r.relative_path,eq(H(C[r.relative_path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob})&&r.commit===M.sha);
 add("core scope remains inactive",P(C["scope.json"]).status==="PREPARED_INACTIVE");
 for(const n of ["source_commit","activation_base","root_control_review","independent_control_review"])add("scope stays unbound "+n,P(C["scope.json"])[n]===null);
 add("actual contract core identity",afterContract.reviewed_commit===M.sha&&afterContract.source_identity_binding_pending===false);
 add("all 17 role pins unchanged by documentary binding",Object.keys(afterContract.roles).length===17&&eq(beforeContract.roles,afterContract.roles));
 for(const k of Object.keys(beforeContract).filter(k=>!["reviewed_commit","source_identity_binding_pending"].includes(k)))add("contract requirement unchanged "+k,eq(beforeContract[k],afterContract[k]));
 const publication=P(O["SOURCE_PUBLICATION.json"]);add("publication binds exact actual metadata",publication.actual_core===M.sha&&publication.actual_tree===M.tree.sha&&eq(publication.actual_parents,M.parents.map(p=>p.sha))&&!publication.source_identity_binding_pending);
 add("function binding points to same actual core",P(O["FUNCTION_BINDINGS.json"]).current_source_origin===M.sha&&!P(O["FUNCTION_BINDINGS.json"]).source_identity_binding_pending);
 const ready=P(O["READINESS.json"]);add("READINESS binds core and awaits controls",ready.source_commit===M.sha&&ready.root_control_review===null&&ready.independent_control_review===null&&ready.activation_base===null&&!ready.activation_authorized&&!ready.native_executed);
 const receipt=P(O["CORE_READBACK_RECEIPT.json"]);add("all 113 current core versions read exactly",receipt.current_file_versions===113&&receipt.complete_new_blob_reads===23&&receipt.retained_complete_bodies_bound_to_current_tree===90&&receipt.whole_current_file_readback_complete);
 add("returned complete runner reproduces current 476 checks",receipt.full_published_ESM_reproduction.author_checks_passed===476&&receipt.full_published_ESM_reproduction.author_checks_failed===0&&receipt.full_published_ESM_reproduction.generated_core_files_exact===23&&receipt.full_published_ESM_reproduction.baseline_input_files_exact===103);
 add("core exact delta is 10 additions and 13 modifications",X.delta.length===23&&X.delta.filter(d=>d.status==="added").length===10&&X.delta.filter(d=>d.status==="modified").length===13);
 const frames=P(O["routing_revision/BINDING_DELTA.json"]).frames;add("six complete documentary frames",frames.length===6);
 for(const f of frames){const n=f.path.slice(X.preparation.prefix.length+1);add("complete documentary before and after "+n,f.before===C[n]&&f.after===O[n]&&eq(f.before_pin,H(f.before))&&eq(f.after_pin,H(f.after)));}
 const allowed=["SOURCE_PUBLICATION.json","FUNCTION_BINDINGS.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","CORE_READBACK_RECEIPT.json","PUBLICATION_READBACK.json","routing_revision/PUBLICATION_HISTORY.json","routing_revision/BINDING_DELTA.json"];
 add("binding changes documentary paths only",eq(Object.keys(O),allowed));
 add("failed original publication remains qualified",P(O["routing_revision/PUBLICATION_HISTORY.json"]).original_attempt.result==="404_NOT_FOUND_NO_SHA");
 add("actual assistance does not infer raw response ownership",P(O["routing_revision/PUBLICATION_HISTORY.json"]).unchanged_assistance.actual_sha===M.sha);
 return {schema:"p196-nine-owned-routing-binding-checks-v1",status:checks.every(x=>x.pass)?"DOCUMENTARY_BINDING_PASS":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,current_control_approval:false,native_executed:false};
}
