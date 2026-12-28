"use strict";
module.exports=function(I,source,physical,report){
const c=JSON.parse(I.refs["current:CONTROL_REVIEW_CONTRACT.json"].content),checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error(id);};
C("current schema/status",report.schema===c.required_report_schema&&report.status===c.required_status);
C("distinct current reviewer",report.reviewer==="Root95 /root"&&report.reviewer_agent==="/root"&&report.source_author==="Serotine134 /root/verification_access"&&report.independent_review===true);
C("actual source and binding",report.reviewed_commit===I.git.core.sha&&report.reviewed_tree===I.git.core.tree.sha&&report.source_binding_commit===I.git.binding.sha);
for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])C("scope:"+k,eq(report[k],c[k]));
for(const [k,v] of Object.entries(c.required_literals))C("required current control:"+k,eq(report[k],v));
for(const [k,v] of Object.entries(c.roles))C("complete current role:"+k,eq(report[k],v));
C("current source/physical results",source.checks_failed===0&&physical.checks_failed===0&&report.checks_passed===source.checks_passed+physical.checks_passed&&report.checks_failed===0);
C("complete actual references",report.complete_ordinary_references===Object.keys(I.refs).length&&report.complete_reference_bytes===Object.values(I.refs).reduce((n,r)=>n+r.pin.bytes,0));
C("native pending boundary",report.native_acceptance===false&&report.original196_status==="UNDECIDED"&&report.source_correction_requested_by_reviewer===false);
C("zero disallowed/replayed operations",["original_requests","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","original_parser_invocations","source_genuine_suites_reexecuted","ref_updates","workflow_activations"].every(k=>report[k]===0));
return{schema:"p196-root95-next-two-control-report-checks-v1",checks_passed:checks.length,checks_failed:0,checks};
};