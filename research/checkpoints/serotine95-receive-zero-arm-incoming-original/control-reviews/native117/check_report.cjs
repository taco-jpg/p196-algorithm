"use strict";
module.exports.check=function(R,I,S,H){
const checks=[],sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),ck=(name,p)=>checks.push({name,pass:!!p});
const F=id=>I.files[id].text,J=id=>JSON.parse(F(id)),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
const C=J("current/binding/REVIEW_CONTRACT.json"),ca=J("current/cases/run-52385031878/CASE.json"),p=ca.providers[0],a=J("current/INPUT_AUTHORITY.json");
C.required_report_fields.forEach(k=>ck("required field "+k,k in R));
ck("current schema/status",R.schema===C.report_schema&&R.status==="PASS");
ck("actual current source",R.source_commit===I.config.source_core&&R.source_commit===C.reviewed_source_commit);
ck("actual binding contract",R.binding_commit===I.config.binding_commit&&R.current_review_contract.commit===I.config.binding_commit&&R.current_review_contract.path===I.files["current/binding/REVIEW_CONTRACT.json"].path&&eq(pin(R.current_review_contract),H(F("current/binding/REVIEW_CONTRACT.json"))));
ck("actual author parent",R.author_final===I.config.author_final&&R.publication_parent===I.config.author_final);
ck("non-author reviewer",R.reviewer==="Native117 /root/native117_retry"&&R.reviewer!==C.author&&R.source_author===C.author&&R.independence.current_receiver_author===false);
ck("prior roles disclosed",R.independence.prior_receiver_baseline_author&&R.independence.earlier_b749_compatibility_author&&R.independence.prior_native_runtime_control_reviewer&&R.independence.historical_approvals_not_extended);
ck("fresh source counts",R.checks_passed===S.checks_passed&&R.checks_failed===S.checks_failed&&S.checks_failed===0&&S.checks_passed>0&&S.checks.every(x=>x.pass));
for(const[k,n]of [["receiver","receive_originals.py"],["validator","validate_originals.py"],["workflow","workflow_candidate.yml.txt"],["prepared_plan","RECEIVE_PLAN.json"]]){const h=H(F("current/"+n));ck("current "+k+" SHA",R[k+"_sha256"]===h.sha256);ck("current "+k+" full origin",R.programs[k].commit===I.config.source_core&&R.programs[k].path===I.files["current/"+n].path&&eq(pin(R.programs[k]),h));}
ck("stage pin",eq(pin(R.programs.producer_stage),H(F("current/NativeGate.stage.py.txt"))));
ck("exact scope",eq(R.scope,I.scope)&&eq(R.scope,{groups:1,providers:1,endpoints:5,members:10,receipts:3,historical_context:132}));
ck("accepted identity",eq(R.accepted_native_identity,a.native_identity)&&R.accepted_source_packet===a.native_source);
ck("actual result origin",R.accepted_result.commit===I.files.result_origin.commit&&R.accepted_result.path===I.files.result_origin.path&&eq(pin(R.accepted_result),I.files.result_origin.pin));
ck("selected object",eq(R.selected_object,p.object)&&R.selected_module===p.module);
ck("five exact endpoints",eq(R.endpoints,p.endpoints)&&R.explicit_imported_types===5);
for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){ck("complete map "+k,eq(R[k],p.full_type[k]));p.endpoints.forEach(ep=>ck("endpoint "+k+" "+ep,eq(R[k][ep],p.full_type[k][ep])));}
ck("source/audit authorities",eq(R.source_authority,p.source_authority)&&eq(R.audit_authority,p.audit_authority));
ck("three receipts",eq(R.accepted_receipts,p.accepted_record.stage_receipts)&&R.accepted_receipts.length===3);
ck("ten members",eq(R.selected_member_paths,[...Object.values(ca.shared_member_paths),...Object.values(p.member_paths)])&&R.selected_member_paths.length===10);
ck("partial partition",eq(R.original_partition,ca.original_partition)&&R.full_cohort_acceptance_present===false);
ck("historical132 prospective133 only",R.historical_context_provider_count===132&&R.prospective_custody_count===133&&typeof R.prospective_custody_qualified==="string"&&R.custody_admitted===false);
ck("context/direct dependencies",R.dependency_context_sha256===ca.dependency_context_sha256&&eq(R.direct_dependency_pins,p.direct_dependency_pins));
ck("artifact/caps",eq(R.artifact,ca.original)&&eq(R.caps,ca.limits));

ck("exact derivative",R.derivative.receiver_frames===13&&R.derivative.workflow_frames===2&&R.derivative.complete_forward_inverse&&R.derivative.callables===26&&R.derivative.literal_callables===22&&R.derivative.literal_validator_bytes===14690&&R.derivative.literal_stage_bytes===5290);
ck("candidate unchanged",R.derivative.candidate_corrections===0&&R.source_or_audit_edited===false&&R.blockers.length===0);
ck("fifteen findings",R.findings_count===15&&R.findings.length===15&&new Set(R.findings.map(x=>x.id)).size===15&&R.findings.every(x=>x.status==="PASS"&&x.finding.length>100&&x.evidence.length>0));
ck("historical baseline controls",R.baseline_controls.length===2&&R.baseline_controls.every(x=>x.source_commit===R.baseline.source_commit));
ck("author counts attributed only",R.author_evidence_attributed.source===390&&R.author_evidence_attributed.binding===76&&R.author_evidence_attributed.returned===499&&R.author_evidence_attributed.rerun_by_reviewer===false);
ck("observer corrections",eq(R.observer_corrections,I.observer_notes)&&R.observer_corrections.some(x=>x.initial_failed===3));
ck("no new execution/custody claim",R.native_acceptance===false&&R.receiving_executed===false&&R.custody_admitted===false);
ck("Root activation/second control",R.activation_owner==="Root95 /root"&&R.second_current_control_required===true);
ck("closed original, archive pending",R.original_latches.native_original==="CLOSED1"&&R.original_latches.native_parser_wrapper==="CLOSED1"&&R.original_latches.native_generic_parser==="CLOSED1"&&R.original_latches.current_archive==="UNREQUESTED0"&&R.original_latches.maximum_future_archive_requests===1);
Object.entries(R.action_counts).forEach(([k,v])=>ck("zero review action "+k,v===0&&I.actions[k]===0));
ck("no P196 decision",R.original196_status==="UNDECIDED"&&R.p196_resolved===false);
ck("complete references",R.evidence.complete_reference_count===Object.keys(I.files).length&&R.evidence.complete_reference_bytes===Object.values(I.files).reduce((n,r)=>n+r.pin.bytes,0));
ck("honest returned boundary",R.reproduction.host_node_claimed===false&&R.reproduction.candidate_execution===false&&R.reproduction.entrypoint==="reproduce.mjs");
return{schema:"p196-native117-zero-arm-current-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
};
