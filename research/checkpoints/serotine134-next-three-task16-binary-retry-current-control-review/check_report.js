function checkRetry16Report(I,B,R,K,H,Q){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const C=JSON.parse(B["bound:CONTROL_REVIEW_CONTRACT.json"]);
 ok("current report schema/status",R.schema===C.required_report_schema&&R.status===C.required_status);
 ok("actual current source identity",R.reviewed_commit===I.reviewed_commit&&R.reviewed_tree===I.reviewed_tree&&R.author_final===I.author_final);
 ok("actual bound contract",R.current_bound_contract.commit===I.binding_commit&&R.current_bound_contract.path===I.prefix+"/CONTROL_REVIEW_CONTRACT.json"&&R.current_bound_contract.git_blob===H(B["bound:CONTROL_REVIEW_CONTRACT.json"]).git_blob);
 ok("distinct non-author reviewer",R.reviewer==="R134 /root/verification_access current Task16 binary-retry control"&&R.source_author===I.source_author&&R.reviewer!==R.source_author);
 for(const[k,v]of Object.entries(C.required_literals))ok("required literal "+k,eq(R[k],v));
 for(const[k,v]of Object.entries(C.roles))ok("complete current role "+k,eq(R[k],v));
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ok("fixed contract "+k,R[k]===C[k]);
 ok("392 actual independent checks",K.checks_passed===392&&K.checks_failed===0&&R.checks_passed===K.checks_passed&&R.checks_failed===0);
 ok("whole ordinary and metadata inputs",R.complete_ordinary_references===Object.keys(I.references).length&&R.complete_ordinary_bytes===Object.values(I.references).reduce((n,r)=>n+r.bytes,0)&&R.complete_metadata_snapshots===Object.keys(I.metadata).length);
 ok("exact current delta counts",R.reversible_file_pairs===19&&R.json_frames===210&&R.text_frames===10&&R.controller_frames===5&&R.reader_frames===1&&R.actual_parent_normalization_fields===5);
 ok("literal complete runtime bodies",R.literal_controller_blocks===28&&R.total_controller_blocks===28&&R.literal_native_methods===7&&R.total_native_methods===7&&R.native_stage_bytes===5290&&R.restoration_programs_changed===0);
 ok("exact452/91/44 cache scope",eq(R.current_cache,{addresses:452,original_commits:91,opaque_leaves:44,inherited_addresses:450,new_ordinary_addresses:2,opaque_body_reads:0}));
 ok("13 substantive findings and no candidate correction",R.findings_count===13&&R.findings.length===13&&R.candidate_corrections.length===0&&R.blockers.length===0);
 ok("historical and author counts not fresh credit",R.inherited_control.reexecuted===false&&R.author_checks.reexecuted_by_reviewer===false&&R.author_checks.source===910&&R.author_checks.returned===1068);
 ok("reviewer-only corrections disclosed",Array.isArray(Q)&&Q.length===3&&Q.every(x=>typeof x.issue==="string")&&Q[2].initial_checks.checks_failed===1);
 ok("no native acceptance or activation",R.native_acceptance===false&&R.lean_parse_verified===false&&R.native_execution_performed===false&&R.activation_base===null&&R.root_activation_pending===true&&R.original196_status==="UNDECIDED");
 ok("no original/ref/opaque actions",Object.entries(R.operations).filter(([k,v])=>typeof v==="number").every(([k,v])=>v===0));
 return {schema:"p196-r134-task16-retry-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
