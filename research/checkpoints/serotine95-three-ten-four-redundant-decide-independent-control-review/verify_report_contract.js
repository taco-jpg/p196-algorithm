function verifyReportContract(r,I,H,core,pub){
const checks=[],C=(id,pass)=>checks.push({id,pass:!!pass}),ct=JSON.parse(I.publication.files["CONTROL_REVIEW_CONTRACT.json"].content),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
C("native-compatible schema",r.schema===ct.required_schema);
C("native-compatible status",r.status===ct.required_status);
C("actual immutable reviewed core",r.reviewed_commit===I.config.core&&r.source_snapshot===I.config.core);
C("actual final documentary binding",r.final_documentary_commit===I.publication.ids.final&&r.final_binding_commit===I.publication.ids.binding&&r.custody_commit===I.publication.ids.custody);
for(const[k,v]of Object.entries({new_module_count:3,new_endpoint_count:3,new_native_stages:9,old_module_count:6}))C("exact "+k,r[k]===v&&ct[k]===v);
C("exact target descriptor",r.target_descriptor_sha256===ct.target_descriptor_sha256);
C("current genuine source peers preserved",r.source_api_reviews_preserved===true);
C("paired source audit unchanged by control author",r.source_audit_changed===false);
C("no blockers",Array.isArray(r.blockers)&&r.blockers.length===0);
for(const[role,p]of Object.entries(ct.roles)){
 const k=p.path.slice(I.config.prefix.length+1),h=H(I.current_files[k].content);
 C("whole role bytes "+role,r[role].bytes===h.bytes&&r[role].bytes===p.bytes);
 C("whole role SHA "+role,r[role].sha256===h.sha256&&r[role].sha256===p.sha256);
 C("whole role Git/path "+role,r[role].git_blob===h.git_blob&&r[role].git_blob===p.git_blob&&r[role].path===p.path);
}
C("only actual current checks credited",r.checks_passed===core.checks_passed+pub.checks_passed&&r.checks_failed===0&&core.checks_failed===0&&pub.checks_failed===0);
C("prior counts separate",r.baseline_reuse.prior_counts_not_added_to_current===true&&r.baseline_reuse.genuine_report_checks_reused===616);
C("all39 accepted targets excluded",same(r.accepted_targets_excluded,I.known_accepted)&&r.accepted_targets_excluded.length===39);
C("native and activation pending",r.native_acceptance===false&&r.current_activation_approved===false);
C("all three full raw and trim maps",Object.keys(r.full_public_types).length===3&&Object.keys(r.raw_public_types).length===3&&Object.keys(r.full_public_types).every(k=>r.full_public_types[k]===r.full_expanded_types[k]&&r.raw_public_types[k]===r.raw_expanded_types[k]&&r.raw_public_types[k].trim()===r.full_public_types[k]));
C("all complete caller counts",same(Object.values(r.explicit_argument_counts),[13,9,13]));
C("reviewer corrections retained",r.reviewer_checker_correction.initial_result.checks_failed===4&&r.reviewer_checker_correction.candidate_changes===0&&r.reviewer_descriptor_input_correction.expected_descriptor_match===true);
C("actual parent amendments retained",r.publication_ancestry.original_core_parent_plan_fulfilled===false&&r.publication_ancestry.source_review_original_final_is_provenance_only===true&&r.publication_ancestry.final_publication_qualification.planned_sole_parent_fulfilled===false);
C("all restricted operations zero",Object.values(r.reviewer_operations).every(x=>x===0));
C("authorship and scope disclosed",r.control_author==="R126 /root/earlier_witness_source"&&r.reviewer==="Incoming /root/incoming_repair_gate"&&r.independence_disclosure.includes("Root authored")&&r.independence_disclosure.includes("R134"));
return{checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
