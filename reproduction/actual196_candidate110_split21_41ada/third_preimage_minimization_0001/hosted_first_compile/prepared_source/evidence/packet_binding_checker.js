return function(d) {
 const checks=[]; const eq=(id,a,b)=>checks.push({id,actual:a,expected:b,pass:JSON.stringify(a)===JSON.stringify(b)});
 for(const [k,v] of Object.entries(d.required)) eq("current_request_field_"+k,d.review[k],v);
 eq("request_field_count",d.request.required_field_count,Object.keys(d.required).length);
 eq("readiness_source",d.readiness.source,d.review.source);
 eq("request_subject_source",d.request.subject_source,d.review.source);
 eq("proposal_source",d.proposal.source,d.review.source);
 eq("proposal_endpoints",d.proposal.ordered_endpoints,d.review.ordered_endpoints);
 eq("proposal_bound_status",d.proposal.limits_status,"PROPOSED_UNMEASURED_PENDING_ROOT_RESERVATION");
 eq("proposal_actual_tuple",d.proposal.actual_binding,null);
 eq("proposal_root_adoption",d.proposal.required_root_adoption,null);
 eq("review_has_no_actual_object",d.review.target_object,null);
 eq("source_original_location_honest",d.review.original_source_preparation_locator,null);
 const paths=d.files.map(f=>f.path);eq("distinct_current_paths",new Set(paths).size,paths.length);
 eq("relative_owned_paths",paths.every(p=>!p.startsWith("/")&&!p.split("/").includes("..")),true);
 return {schema:"p196.third_preimage_minimization.new_packet_binding_checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,prior_source_checks_replayed:0,finite_predicates_evaluated:0};
};
