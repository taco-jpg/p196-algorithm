function verifyReportContract(report,i,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),c=JSON.parse(i.publication.files["CONTROL_REVIEW_CONTRACT.json"].content);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("required control schema",report.schema===c.required_schema);
 add("required current source status",report.status===c.required_status);
 add("actual reviewed core",report.reviewed_commit===c.reviewed_commit);
 add("actual source snapshot",report.source_snapshot===c.source_snapshot);
 add("actual final documentary commit",report.final_documentary_commit===i.config.final);
 add("actual final binding commit",report.final_binding_commit===i.config.binding);
 for(const n of ["new_module_count","new_endpoint_count","new_native_stages","old_module_count"])add("exact scope "+n,report[n]===c[n]);
 add("exact whole target descriptor",report.target_descriptor_sha256===c.target_descriptor_sha256);
 add("source API reviews preserved",report.source_api_reviews_preserved===true);
 add("source and audits unchanged",report.source_audit_changed===false);
 add("no current review blocker",report.checks_failed===0&&Array.isArray(report.blockers)&&report.blockers.length===0);
 add("native and activation status remain pending",report.native_acceptance===false&&report.current_activation_approved===false);
 const names=Object.keys(c.roles);
 add("eight required control roles",names.length===8&&names.every(n=>Object.hasOwn(report,n)));
 for(const n of names){
  const b=report[n],x=c.roles[n],name=x.path.slice(i.config.prefix.length+1),record=i.current.files[name]||i.baseline.roles[n],p=H(record.content);
  add("whole actual role "+n,b.path===x.path&&b.bytes===x.bytes&&b.sha256===x.sha256&&b.git_blob===x.git_blob&&p.bytes===b.bytes&&p.sha256===b.sha256&&p.git_blob===b.git_blob);
 }
 const types=JSON.parse(i.current.files["FULL_TYPE_INVENTORY.json"].content);
 for(const module of types.modules)for(const endpoint of module.endpoints){
  add("full source and expanded maps "+endpoint,report.full_public_types[endpoint]===module.full_public_types[endpoint]&&report.full_expanded_types[endpoint]===module.full_expanded_types[endpoint]&&report.full_public_types[endpoint]===report.full_expanded_types[endpoint]);
  add("complete raw source and audit maps "+endpoint,report.raw_public_types[endpoint]===module.raw_public_types[endpoint]&&report.raw_expanded_types[endpoint]===module.raw_expanded_types[endpoint]);
 }
 add("exact three endpoint count",Object.keys(report.full_public_types).length===3&&Object.keys(report.full_expanded_types).length===3);
 add("all three assigned genuine peers retained",report.selected_sources.length===3&&report.selected_sources.every((s,n)=>s.genuine_source_api_review.commit===i.expected_sources[n].peer_origin.commit&&s.genuine_source_api_review.path===i.expected_sources[n].peer_origin.path));
 add("actual ordered four-parent core",eq(report.core_publication_parents,i.config.core_parents));
 add("unfulfilled direct-seven plan disclosed",report.publication_ancestry.original_direct_seven_parent_plan_fulfilled===false&&report.publication_ancestry.actual_required_source_and_review_ancestry_fulfilled===true);
 add("future control finals remain actual activation ancestors",report.publication_ancestry.current_control_finals_must_be_actual_activation_ancestors===true);
 add("all39 accepted modules excluded",report.accepted_targets_excluded.length===39&&eq(report.accepted_targets_excluded,i.expected_accepted));
 add("reviewer authority bound to static controls",Object.values(report.reviewer_operations).every(x=>x===0));
 return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
