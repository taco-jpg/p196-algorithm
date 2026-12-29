"use strict";
function checkReport(report,input,current,H,U){
 const checks=[],c=(name,ok)=>checks.push({name,pass:ok===true}),eq=(name,a,b)=>c(name,U.equal(a,b)),K=JSON.parse(input.binding["binding/REVIEW_CONTRACT.json"]),F=input.current,C=JSON.parse(F["cases/run-52428315379/CASE.json"]),R=JSON.parse(input.refs.result);
 for(const field of K.required_report_fields)c("required."+field,Object.prototype.hasOwnProperty.call(report,field));
 eq("schema",report.schema,K.report_schema);eq("status",report.status,"PASS");eq("source",report.source_commit,input.identity.core);eq("tree",report.source_tree,input.identity.tree);eq("subtree",report.source_subtree,input.identity.subtree);eq("binding",report.source_binding_commit,input.identity.binding);eq("review-parent",report.review_parent_commit,input.identity.final);
 c("reviewer-distinct",report.reviewer==="Serotine134 /root/verification_access"&&report.reviewer!==K.author);eq("author",report.source_author,K.author);
 eq("current-count",report.checks_passed,current.checks_passed);eq("current-zero",report.checks_failed,0);c("current-checks-pass",current.status==="PASS"&&current.checks_failed===0);
 for(const [field,path]of [["receiver_sha256","receive_originals.py"],["validator_sha256","validate_originals.py"],["workflow_sha256","workflow_candidate.yml.txt"],["prepared_plan_sha256","RECEIVE_PLAN.json"]])eq(field,report[field],H(F[path]).sha256);
 eq("current-scope",report.current_scope,current.summary.current_scope);eq("selected-modules",report.selected_modules,C.providers.map(x=>x.module));eq("full-endpoints",report.endpoints,C.providers.flatMap(x=>x.endpoints));eq("endpoint-count",report.full_endpoint_count,4);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])eq("all-maps."+key,report[key],Object.assign({},...C.providers.map(p=>p.full_type[key])));
 eq("partition",report.original_partition,R.partition);eq("job-failure",report.original_job_conclusion,"failure");eq("no-whole-cohort-promotion",report.full_cohort_native_acceptance,false);eq("identity",report.native_identity,R.identity);
 eq("artifact",report.artifact_identity,C.original);eq("archive-latch",report.archive_latch,{owner:"Root95",state:"UNREQUESTED0",requests:0,maximum_requests:1});eq("original-closed",report.original_parser_latches,{original:"CLOSED_SPENT1",parser:"CLOSED_SPENT1"});
 eq("no-custody",report.current_received_carrier,null);eq("root-owner",report.root_activation_required,true);eq("limits",report.limits,C.limits);eq("known-bytes",report.known_selected_bytes,current.summary.known_selected_bytes);
 eq("numeric-token-count",report.receipt_numeric_tokens,55);eq("receipt-pins",report.receipt_serialized_pins,JSON.parse(F["STAGE_RECORD_BINDINGS.json"]).serialized_record_pins);
 eq("all12-required-findings",report.required_contract_findings,K.required_findings);eq("findings-count",report.findings.length,12);
 for(let i=0;i<K.required_findings.length;i++)c("finding-coverage."+i,report.findings.some(f=>f.contract_requirements.includes(i)&&f.conclusion.length>150&&f.evidence.length>0));
 eq("no-blockers",report.blockers,[]);eq("no-candidate-edits",report.candidate_changes,0);eq("global-unresolved",report.original196_status,"UNRESOLVED");
 for(const k of ["receiver_execution","validator_execution","actual_transcript_parser","synthetic_transcript_parser","original_requests","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","old_author_or_review_suites","ref_mutations","workflow_actions"])eq("zero."+k,report.operations[k],0);
 eq("30-whole-references",report.whole_inputs.ordinary_references,30);eq("reference-bytes",report.whole_inputs.ordinary_reference_bytes,input.ref_origins.reduce((n,x)=>n+x.bytes,0));eq("24-whole-core",report.whole_inputs.core_files,24);
 eq("author-count-attribution",[report.author_evidence_separately_attributed.source_checks,report.author_evidence_separately_attributed.binding_checks,report.author_evidence_separately_attributed.returned_total,report.author_evidence_separately_attributed.returned_artifact_checks],[445,80,559,34]);
 c("author-suite-not-run",report.author_evidence_separately_attributed.author_checker_reexecuted===false);eq("observer-only-four",[report.reviewer_only_corrections.initial_passed,report.reviewer_only_corrections.initial_failed,report.reviewer_only_corrections.candidate_edits],[822,4,0]);
 const failed=checks.filter(x=>!x.pass);return{schema:"serotine134-r198-control-report-contract-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks};
}
module.exports={checkReport};
