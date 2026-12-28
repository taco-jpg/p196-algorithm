"use strict";
function verifyReport(r,c,b,s) {
 const checks=[], ck=(name,ok)=>checks.push({name,pass:!!ok});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 ck("current report schema",r.schema===c.required_report_schema);
 ck("source-only status",r.status===c.required_status);
 ck("actual source commit",r.reviewed_commit===c.reviewed_commit&&r.reviewed_commit===b.source_commit);
 ck("actual source tree",r.reviewed_tree===b.source_tree);
 ck("independent current reviewer",r.reviewer==="Root95 /root"&&r.source_author==="Native117 /root/native117_retry"&&r.independent_review===true);
 for(const k of ["new_module_count","new_endpoint_count","new_native_stages","old_module_count","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck("scope:"+k,r[k]===c[k]);
 for(const [k,v]of Object.entries(c.required_literals))ck("required literal:"+k,eq(r[k],v));
 for(const [k,v]of Object.entries(c.roles))ck("role:"+k,eq(r[k],v)&&eq(v,b.roles[k]));
 for(const k of c.required_positive_fields)ck("positive:"+k,Number.isInteger(r[k])&&r[k]>0);
 for(const k of c.required_nonempty_fields)ck("nonempty:"+k,typeof r[k]==="string"&&r[k].trim().length>0);
 ck("source checks actual",s.status==="PASS"&&s.checks_failed===0&&r.checks_passed===s.checks_passed);
 ck("complete references",r.complete_ordinary_references===s.reference_count&&r.complete_reference_bytes===s.reference_bytes);
 ck("sixteen substantive findings",r.findings_count===16&&r.findings.length===16&&r.findings.every(f=>f.claim&&f.evidence));
 ck("no mathematical acceptance",r.native_acceptance===false&&r.independent_source_approval===false&&r.original196_status==="UNDECIDED");
 for(const k of ["original_requests","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","original_parser_invocations","source_genuine_suites_reexecuted","ref_updates","workflow_activations","baseline_control_checks_reexecuted"])ck("no operation:"+k,r[k]===0);
 ck("two exact role controls",eq(c.controls_required,["root","independent"])&&c.distinct_reviewer_strings_required===true);
 ck("five exact freeze fields",eq(c.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("observer corrections disclosed",r.observer_corrections.length===2);
 return {schema:"p196-root95-upper-fourth-control-report-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={verifyReport};
