function verifyReportContract(r,i,result,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),c=i.config,s=JSON.parse(i.publication.files["scope.json"].content),k=JSON.parse(i.publication.files["CONTROL_REVIEW_CONTRACT.json"].content);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("schema",r.schema===k.required_schema);add("status",r.status===k.required_status);
 add("actual reviewed core",r.reviewed_commit===c.core);add("actual source snapshot",r.source_snapshot===c.core);
 add("actual final",r.final_documentary_commit===c.final);add("actual binding",r.final_binding_commit===c.binding);
 add("actual base",r.actual_base===c.base);
 for(const [n,v]of Object.entries(c.expected_counts))add(n,r[n]===v);
 add("descriptor",r.target_descriptor_sha256===c.descriptor);
 add("source reviews preserved",r.source_api_reviews_preserved===true&&r.source_audit_changed===false);
 add("no blocker",r.checks_failed===0&&r.blockers.length===0);
 add("actual current check count",r.checks_passed===result.checks_passed&&result.checks_failed===0);
 add("native remains pending",r.native_acceptance===false&&r.current_activation_approved===false);
 for(const [role,pin]of Object.entries(k.roles))add("exact role "+role,eq(r[role],pin));
 add("complete exact current source selection",r.selected_sources.length===5&&r.selected_sources.every((x,n)=>x.module===s.targets[n].module&&eq(x.endpoints,s.targets[n].endpoints)&&eq(x.genuine_source_review,s.targets[n].original_source_review)&&x.source.commit===s.targets[n].source_origin_commit&&x.audit.commit===s.targets[n].audit_origin_commit));
 for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","explicit_argument_counts"])add("complete "+map,eq(r[map],result[map])&&Object.keys(r[map]).length===9);
 add("source authorship and genuine peers retained",r.control_author==="R126 /root/earlier_witness_source"&&r.reviewer==="Incoming /root/incoming_repair_gate"&&r.selected_sources.every((x,n)=>x.reviewer_is_source_author===(n===0)&&x.mathematical_review_reexecuted===false)&&r.selected_sources[0].genuine_source_review.commit==="9251e231f634aa15a9006c4ae115f43ee37cfec9"&&r.independence_disclosure.length>200);
 add("all34 accepted targets excluded",r.accepted_targets_excluded.length===34&&r.accepted_targets_excluded.every(x=>!s.targets.some(t=>t.module===x)));
 add("all recorded forbidden operations zero",Object.values(r.reviewer_operations).every(x=>x===0));
 add("fixed exact executable delta",r.changes.controller_substitutions===19&&r.changes.workflow_display_substitutions===3&&r.changes.restorer_substitutions===0&&r.changes.unchanged_callables===27&&r.changes.unchanged_nested_closures===2);
 add("unrelated intake not used",r.review_scope_limits.unrelated_six_profiles_intake==="UNKNOWN / NO RETRY; not used as current dependency");
 add("executed SIX baseline and distinct current FIVE",r.baseline_reuse.core==="ab773d3ca484abb3397088d36f17b0805d401e65"&&r.new_module_count===5&&r.new_endpoint_count===9);
 add("same actual historical partial result",r.prior_original_result.accepted_module_count===1&&r.prior_original_result.accepted_endpoint_count===1&&r.prior_original_result.checks_passed===199);
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
