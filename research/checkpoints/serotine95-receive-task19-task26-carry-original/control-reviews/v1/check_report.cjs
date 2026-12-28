"use strict";
function runReport(I,H,R,C){
 const out=[],ck=(id,pass)=>out.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const X=Object.fromEntries(I.references.map(x=>[x.alias,x])),J=k=>JSON.parse(X[k].content),K=J("binding/CURRENT_REVIEW_CONTRACT.json"),P=J("current/RECEIVE_PLAN.json"),cs=J("current/cases/run-52289908648/CASE.json");
 for(const k of K.required_report_fields)ck("required/"+k,Object.prototype.hasOwnProperty.call(R,k));
 ck("schema",R.schema===K.report_schema);ck("status",R.status==="PASS");ck("current-source",R.source_commit===K.reviewed_source_commit);
 ck("source-reviewer",R.reviewer==="V1 /root/v1_minimal_review"&&R.reviewer!==K.author);
 ck("source-check-count",R.checks_passed===C.checks_passed&&R.checks_failed===0&&C.checks_failed===0&&R.checks_passed>0);
 for(const [f,path] of [["receiver_sha256","receive_originals.py"],["validator_sha256","validate_originals.py"],["workflow_sha256","workflow_candidate.yml.txt"],["prepared_plan_sha256","RECEIVE_PLAN.json"],["transport_exception_sha256","TRANSPORT_EXCEPTION.json"]])ck("hash/"+f,R[f]===H(X["current/"+path].content).sha256);
 ck("exact-transport",R.prior_archive_tool_requests===1&&R.authorized_receiver_archive_requests===1&&R.combined_archive_transfer_limit===2);
 ck("selected-modules",eq(R.selected_modules,P.module_order));ck("fixed-counts",eq([R.group_count,R.selected_module_count,R.selected_member_count,R.full_endpoint_count,R.original_stage_receipts],[1,2,17,6,6]));
 ck("historical-count",R.historical_provider_count===124);ck("prospective-only",R.prospective_counts_require_actual_custody===true&&R.prospective_selected_provider_count===126&&R.prospective_global_provider_count===127);
 ck("all-full-types",eq(R.full_type_inventory,cs.providers.map(p=>p.full_type)));ck("actual-origins",eq(R.original_source_audit_origins,cs.providers.map(p=>({module:p.module,source:p.source_authority,audit:p.audit_authority}))));
 ck("object-metadata",eq(R.original_object_pins,cs.providers.map(p=>({module:p.module,...p.object}))));
 ck("complete-inputs",R.complete_inputs.reference_count===44&&R.complete_inputs.bytes===I.references.reduce((s,r)=>s+r.bytes,0));
 ck("no-execution",R.receiver_executed===false&&R.activation_performed===false&&R.new_carrier_origins===null);
 ck("zero-restricted-actions",Object.entries(R.reviewer_actions).filter(([k])=>k!=="ordinary_source_metadata_reads").every(([,v])=>v===0));
 ck("p196-unresolved",R.original196_status==="UNDECIDED");ck("separate-author",R.author_checks_attributed_separately.source===571&&R.author_checks_attributed_separately.returned===612&&R.author_checks_attributed_separately.replayed_in_review===false);
 ck("baseline-disclosure",R.findings.some(f=>f.detail.includes("V1 authored baseline")&&f.detail.includes("Native117 authored")));
 ck("whole-eighteen-findings",R.findings.length===18&&R.findings.every(f=>f.status==="PASS"&&f.title&&f.detail));
 ck("initial-source-not-approved",R.superseded_source==="d1cd0d50490a6046533b448bb3a40cbc98ce2b54"&&R.superseded_binding==="bd5d98f5a55749dd566f6e8afaa846ac2938df73");
 return {schema:"p196-task19-task26-v1-report-contract-checks-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}
module.exports={runReport};
