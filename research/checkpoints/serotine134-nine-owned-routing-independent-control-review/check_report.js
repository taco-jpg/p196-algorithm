function reviewRoutingReport(R,I,C,F,S,T,H){
 const K=JSON.parse(F["CONTROL_REVIEW_CONTRACT.json"]),root=JSON.parse(I.binding_evidence.root_report.body),scope=JSON.parse(C["scope.json"]);
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 ck("current required schema",R.schema===K.required_report_schema);
 ck("current required status",R.status===K.required_status);
 ck("actual current source origin",R.reviewed_commit===I.core_commit&&K.reviewed_commit===I.core_commit);
 ck("actual qualified author final",R.candidate_author_final===I.author_final&&R.actual_author_final.commit===I.author_final);
 ck("standalone binding remains unpublished",R.candidate_binding.standalone_binding_commit===null&&I.standalone_binding_commit===null);
 ck("distinct current reviewer",typeof R.reviewer==="string"&&R.reviewer.length>0&&R.reviewer!==root.reviewer);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck("current contract field "+k,R[k]===K[k]);
 for(const [k,v] of Object.entries(K.required_literals))ck("current literal "+k,eq(R[k],v));
 for(const [role,p] of Object.entries(K.roles)){const n=p.path.slice(I.prefix.length+1);ck("complete current role "+role,eq(R[role],p)&&pinEq(H(C[n]),p));}
 ck("all seventeen roles",Object.keys(K.roles).length===17);
 ck("fresh counts exactly 420 plus 184",R.checks_passed===S.checks_passed+T.checks_passed&&S.checks_passed===420&&T.checks_passed===184&&R.checks_passed===604);
 ck("all source checks pass",S.checks_failed===0&&T.checks_failed===0&&R.checks_failed===0&&R.blockers.length===0);
 ck("old control counts excluded",R.historical_controls.included_in_current_count===false&&R.historical_controls.root.current_routing_approval===false&&R.historical_controls.independent.current_routing_approval===false);
 ck("author whole runner counts separate",R.author_reproduction.core_checks_passed===476&&R.author_reproduction.binding_checks_passed===52&&R.author_reproduction.included_in_current_count===false);
 ck("current Root approval separate",R.current_root_control.checks_passed===81&&R.current_root_control.own_checks_counted_here===false);
 ck("Root report actual complete pin",pinEq(H(I.binding_evidence.root_report.body),R.current_root_control.pin));
 ck("actual planned Root parent",R.publication_history.actual_current_Root_report_parent===I.planned_report_parent&&R.current_root_control.origin.commit===I.planned_report_parent);
 ck("exact three routing fields",R.behavioral_delta.count===3&&R.behavioral_delta.changed_values.length===3);
 ck("twenty-seven whole regions retained",R.behavioral_delta.whole_controller_regions_unchanged===27);
 ck("provider source audit and resources retained",R.behavioral_delta.all_restorers_and_source_audit_packets_unchanged&&R.behavioral_delta.resource_permission_changes===0);
 ck("inactive scope with four null bindings",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 ck("only documented five activation fields",eq(R.runtime_guard_binding.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("current strict control identities",R.runtime_guard_binding.current_control_hashes_required&&R.runtime_guard_binding.distinct_reviewers_required);
 ck("original authorship disclosed",R.independence.original_nine_author==="R134"&&R.independence.routing_author==="Incoming"&&R.independence.routing_source_authorship===false);
 ck("fifteen substantive findings",R.findings_count===15&&eq(R.findings,I.findings));
 ck("all source identities retained",R.source_api_identities.length===9&&R.source_api_identities.every(x=>x.unchanged));
 ck("complete actual text custody",R.complete_readbacks.current_core_texts===113&&R.complete_readbacks.current_final_versions===16&&I.text_references.length===141);
 ck("reference cache is complete immutable UTF8",I.text_references.every(x=>/^[a-f0-9]{40}$/.test(x.commit)&&pinEq(x,I.pins[x.git_blob]))&&new Set(I.text_references.map(x=>x.git_blob)).size===141);
 ck("no forbidden operations",Object.values(R.operations).every(x=>x===0));
 ck("no native or Python approval",!R.native_acceptance&&!R.python_syntax_checked&&!R.python_executed&&!R.lean_executed&&!R.branch_activation_authorized);
 ck("P196 remains undecided",R.original196_status==="UNDECIDED");
 ck("author publication qualifications retained",R.publication_history.two_author_snapshot_failures_preserved&&R.publication_history.additional_root_failure.result==="404_NO_SHA");
 ck("source deltas require no candidate corrections",R.candidate_corrections.length===0);
 return {schema:"p196-nine-owned-routing-independent-report-contract-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source_checks_counted_separately:604};
}
