"use strict";
function run(R,I,H){
 const rows=[],C=(name,pass)=>rows.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=r=>({commit:r.ref,path:r.path,...r.hash});
 C("current review schema",R.schema==="p196-next-four-union126-independent-parser-source-review-v1");
 C("current source-only status",R.status==="PARSER_SOURCE_PASS_ACTUAL_INPUT_PENDING");
 C("actual source identity",R.reviewed_commit===I.source_core&&R.source_origin===I.source_core&&R.source_tree===I.metadata.coreCommit.tree.sha);
 C("actual author identity",R.author_final===I.author_final&&R.author_tree===I.metadata.authorCommit.tree.sha);
 for(const [r,k]of [["parser","native_transcript_parser.cjs"],["static_packet","STATIC_INPUTS.json"],["runner","run_parser.mjs"],["contract","PARSER_CONTRACT.json"]])C("exact report "+r,eq(R[r],pin(I.references[k])));
 C("exact runtime control",eq(R.current_runtime_control,pin(I.runtime_control)));
 C("current check count",R.checks_passed===140&&R.checks_failed===0&&R.blockers.length===0);
 C("complete fourteen findings",R.findings_count===14&&R.findings.length===14);
 C("fixed4/9/12/126",eq(R.fixed_counts,{modules:4,endpoints:9,native_stages:12,retained_providers:126,prospective_modules:130}));
 C("whole complete types",eq(R.full_type_inventory,JSON.parse(I.references.native_full_types.content)));
 C("strict generic/stage pins",R.generic_prefix_pin.bytes===25151&&R.native_stage_pin.bytes===5290&&R.adaptation_frames===9);
 C("twenty complete ordinary references",R.complete_ordinary_reference_count===20);
 C("independent current provenance",R.reviewer!==R.source_author&&R.prior_consultation.includes("Root authored")&&R.author_checks_attributed.executed_by_this_reviewer===0);
 C("observer correction retained",R.reviewer_corrections.length===1&&R.reviewer_corrections[0].initial_failed===2&&R.candidate_source_changed===false);
 for(const k of ["actual_parser_invocations","synthetic_parser_invocations","original_log_reads","original_endpoint_requests","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","old_author_or_synthetic_suite_executions","ref_mutations","workflow_mutations"])C("zero operation "+k,R[k]===0);
 C("no native or custody claim",R.acceptance_claimed===false&&R.provider_custody_performed===false&&R.p196_status==="UNDECIDED");
 return {passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows};
}
module.exports={run};
