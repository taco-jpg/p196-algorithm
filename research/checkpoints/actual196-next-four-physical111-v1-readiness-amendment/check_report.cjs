"use strict";
function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
function eq(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function run(R,I){
 const rows=[],C=(name,pass)=>rows.push({name,pass:pass===true}),K=JSON.parse(I.contract.content);
 C("strict current schema",R.schema===K.required_report_schema);C("strict pending-native status",R.status===K.required_status);
 C("unchanged native source identity",R.reviewed_commit===K.reviewed_commit&&R.reviewed_commit===I.native_source);
 for(const f of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])C("exact fixed "+f,eq(R[f],K[f]));
 for(const [f,v]of Object.entries(K.required_literals))C("required "+f,eq(R[f],v));
 for(const [f,v]of Object.entries(K.roles))C("exact role "+f,eq(R[f],v));
 for(const f of K.required_positive_fields)C("positive "+f,Number.isInteger(R[f])&&R[f]>0);
 for(const f of K.required_nonempty_fields)C("nonempty "+f,typeof R[f]==="string"&&R[f].trim().length>0);
 C("current focused count",R.checks_passed===231&&R.checks_failed===0);
 C("actual physical repair",R.deployment_repair_commit===I.repair_commit&&R.deployment_repair_tree===I.afterPath.commit.tree.sha&&R.deployment_repair_subtree===I.afterPath.leaf.sha&&R.retired_parent===I.retired_parent);
 C("complete physical before and after",eq(R.physical_before,{exact:3,missing:108,total:111})&&eq(R.physical_after,{exact:111,missing:0,total:111}));
 C("exact narrow delta",eq(R.exact_delta,{top_level_links:2,added_blobs:108,modified_blobs:0,deleted_blobs:0}));
 C("both earlier controls superseded for readiness",R.supersession.prior_v1_control===I.prior_v1_control.ref&&R.supersession.prior_root_control===I.prior_root_control.ref&&R.supersession.status==="SUPERSEDED_FOR_FUTURE_ACTIVATION_BY_CURRENT_PHYSICAL111_AMENDMENT");
 C("old source scope not replayed or recredited",R.prior_scope_authorities.executed_here===0&&R.operations.old_source_suites===0);
 C("unchanged roles/cache/targets",R.unchanged_roles===77&&R.unchanged_target_copies===12&&R.unchanged_cache_leaves===529&&R.unchanged_prior_preparation_blobs===661);
 C("nine findings",R.findings_count===9&&R.findings.length===9);
 C("explicit earlier review omission",R.reviewer_qualification.includes("missed the separate physical111")&&R.supersession.field==="physical_portable_inventory_exact");
 C("all restricted operations zero",Object.values(R.operations).every(v=>v===0));
 C("no theorem/native/custody approval",R.native_acceptance===false&&R.p196_status==="UNDECIDED"&&R.current_activation_ready_from_this_report_alone===false&&R.activation_requires_distinct_root111_control===true);
 C("controller/proofs/preflight unchanged",R.source_or_audit_edited===false&&R.controller_edited===false&&R.preflight_weakened===false);
 return {passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows};
}
module.exports={run};
