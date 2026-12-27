function checkBinding(I){
 const checks=[],ck=(name,x)=>{checks.push({name,passed:!!x});if(!x)throw Error(name)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const a=JSON.parse(I.before_contract),b=JSON.parse(I.after_contract),r=JSON.parse(I.before_readiness),s=JSON.parse(I.after_readiness),scope=JSON.parse(I.scope),sha=I.source_metadata.sha;
 ck("actual source sole DATA child",I.source_metadata.parents.length===1&&I.source_metadata.parents[0].sha===I.data_metadata.sha);
 ck("old current contract pending",a.reviewed_commit===null&&a.source_identity_binding_pending===true);
 ck("current source binding exact",b.reviewed_commit===sha&&b.source_identity_binding_pending===false);
 const inverse=JSON.parse(I.after_contract);inverse.reviewed_commit=null;inverse.source_identity_binding_pending=true;
 ck("contract only two fields",eq(inverse,a));ck("all52 roles literal",Object.keys(b.roles).length===52&&eq(b.roles,a.roles));
 ck("old readiness pending",r.source_core===null&&r.current_source_identity_bound===false);
 const ri=JSON.parse(I.after_readiness);ri.source_core=null;ri.current_source_identity_bound=false;ck("readiness only two fields",eq(ri,r));
 ck("readiness actual current source",s.source_core===sha&&s.current_source_identity_bound===true);
 ck("no controls claimed",b.current_approval===null&&s.root_control_review===null&&s.independent_control_review===null&&s.activation_base===null);
 ck("prepared scope unchanged inactive",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("fixed counts7 eleven21 117",scope.new_module_count===7&&scope.new_endpoint_count===11&&scope.new_native_stages===21&&scope.old_module_count===117&&b.old_module_count===117);
 const leaves=new Map(I.current_source_leaves.map(x=>[x.path,x])),paths=new Set([...leaves.keys(),...I.prepared_document_paths]);
 for(const path of [...new Set(I.control_paths.concat(I.executable_paths))])ck("required prepared file "+path,paths.has(path));
 for(const [role,p]of Object.entries(b.roles)){const rel=p.path.slice(I.prefix.length+1),e=leaves.get(rel);ck("source role unchanged "+role,e&&e.sha===p.git_blob&&e.size===p.bytes&&e.type==="blob"&&e.mode==="100644")}
 ck("separate current author counts",I.current_author_result.passed===414&&I.current_author_result.failed===0&&I.separate_author_history.restoration===132&&I.separate_author_history.data===315);
 return {schema:"p196-native117-documentary-binding-checks-v1",passed:checks.length,failed:0,checks,reviewed_commit:sha,native_processes:0,original_requests:0,opaque_payload_reads:0,source_checker_rerun:false};
}
