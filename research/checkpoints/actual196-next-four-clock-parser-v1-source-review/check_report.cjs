"use strict";
function checkReport(r,c,delta,source){
 const C=[],ck=(name,v)=>C.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 ck("schema",r.schema==="p196-next-four-union126-independent-parser-source-review-v1");ck("status",r.status==="PARSER_SOURCE_PASS_ACTUAL_INPUT_PENDING");ck("actual source",r.reviewed_commit===source&&r.source_origin===source);
 for(const [role,p] of [["parser","parser_pin"],["static_packet","static_packet_pin"],["hash_runtime","hash_runtime_pin"]])ck("full current "+role,pin(r[role],c[p]));
 ck("runtime source",r.current_native_source===c.current_native_source);ck("counts",eq(r.fixed_counts,c.fixed_counts));ck("two frames",r.adaptation_frames===2&&delta.frames.length===2);ck("generic",pin(r.generic_prefix_pin,delta.generic_pin));ck("full types",r.full_type_inventory.modules.reduce((n,x)=>n+x.endpoints.length,0)===9);ck("old object count",r.old_object_count===126);ck("positive check count",r.checks_passed>0&&r.checks_failed===0);
 for(const k of ["actual_parser_invocations","synthetic_parser_invocations","original_log_reads","original_endpoint_requests","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","old_author_or_synthetic_suite_executions","ref_mutations","workflow_mutations"])ck("zero "+k,r[k]===0);
 ck("no acceptance",r.acceptance_claimed===false&&r.provider_custody_performed===false);ck("external latch",r.external_one_shot_owner==="Root");ck("no candidate edit",r.candidate_source_changed===false);
 return {schema:"p196-parser-source-report-contract-checks-v1",passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length,checks:C};
}
module.exports={checkReport};
