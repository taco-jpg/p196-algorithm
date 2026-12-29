"use strict";
const U=require("./review_utils.cjs");
function checkReport(I,R,G,M){
 const Q=[],c=(name,p)=>Q.push({name,pass:p===true}),eq=(n,a,b)=>c(n,U.same(a,b)),C=JSON.parse(I.binding.contract),B=JSON.parse(I.binding.source_binding);
 eq("schema",R.schema,C.required_report_schema);eq("status",R.status,C.required_status);eq("reviewed-commit",R.reviewed_commit,C.reviewed_commit);
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])eq("scope/"+k,R[k],C[k]);
 for(const [k,v]of Object.entries(C.required_literals))eq("literal/"+k,R[k],v);
 for(const k of C.required_positive_fields)c("positive/"+k,typeof R[k]==="number"&&Number.isInteger(R[k])&&R[k]>0);
 for(const k of C.required_nonempty_fields)c("nonempty/"+k,typeof R[k]==="string"&&R[k].trim().length>0);
 for(const [role,p]of Object.entries(C.roles))eq("role/"+role,R[role],p);
 eq("independent-reviewer",R.reviewer_agent,"/root/verification_access");c("excluded-author",R.reviewer_agent!==C.excluded_runtime_author_agent&&R.source_author_agent===C.excluded_runtime_author_agent);
 eq("actual-source-tree",R.source_tree,B.source_tree);eq("actual-preparation-tree",R.preparation_tree,B.preparation_tree);eq("actual-author-final",R.author_final,I.author_final);
 eq("source-binding",R.source_binding,"b0b2a0beea31c5a1f9f0a64d65b22b1e6621421c");
 const all=Object.values(G).flat(),passed=all.filter(x=>x.pass).length;eq("source-check-count",R.checks_passed,passed);eq("source-check-failures",all.filter(x=>!x.pass).length,0);eq("group-counts",R.source_control_checks,Object.fromEntries(Object.entries(G).map(([k,v])=>[k,{passed:v.filter(x=>x.pass).length,failed:v.filter(x=>!x.pass).length}])));
 eq("complete-input-values",R.complete_reference_count,M.input_value_count);eq("complete-input-files",R.complete_input_files,M.unique_file_count);eq("complete-input-bytes",R.complete_reference_bytes,M.complete_reference_bytes);
 eq("freeze-fields",R.root_only_freeze_fields,C.freeze_fields);eq("current-source-status",R.native_acceptance,false);eq("global-claim",R.p196_resolved,false);
 for(const k of ["controller_invocations","installer_invocations","native_processes","accepted_proof_replays","prior_suite_replays","original_requests","parser_invocations","archive_requests","opaque_body_reads","workflow_actions","ref_mutations"])eq("operation/"+k,R.operations[k],0);
 eq("resolved-source-objection",R.current_source_correction.rejected_source,"e5b213e1e1eaaf4dc5d7e466710879c4cb6eb05d");eq("corrected-source",R.current_source_correction.corrected_source,I.source_commit);eq("correction-author",R.current_source_correction.author,C.excluded_runtime_author_agent);
 c("substantive-findings",Array.isArray(R.findings)&&R.findings.length>=12);c("participation-disclosed",R.independence.current_runtime_author===C.excluded_runtime_author_agent&&R.independence.reviewer_authored_current_runtime===false);
 return Q;
}
module.exports={checkReport};
