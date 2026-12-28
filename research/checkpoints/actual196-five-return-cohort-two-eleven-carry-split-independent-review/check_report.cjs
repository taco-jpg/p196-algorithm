"use strict";
function run(reports,inputs,sourceChecks){
 const checks=[];function C(module,name,ok){checks.push({module,name,ok:!!ok});}
 function stable(x){if(Array.isArray(x))return x.map(stable);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));return x;}
 const eq=(x,y)=>JSON.stringify(stable(x))===JSON.stringify(stable(y));
 const refs=Object.fromEntries(inputs.references.map(r=>[r.id,r])),inventory=JSON.parse(refs.r005.content),binding=JSON.parse(refs.r026.content);
 C("all","exact three successor reports",eq(Object.keys(reports).sort(),["Task44","Task52","low00"].sort()));
 for(const id of ["Task44","Task52","low00"]){
  const r=reports[id],m=inventory.modules.find(x=>x.id===id),b=binding.source_bindings.find(x=>x.id===id),x=sourceChecks.modules[id].current_extracted;
  C(id,"strict standard schema",r.schema==="p196-independent-source-api-review-v1");
  C(id,"strict source-only pass status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false&&r.checks_failed===0&&r.checks_passed>0&&eq(r.blockers,[]));
  C(id,"current reviewed snapshot",r.reviewed_commit===binding.source_core);
  C(id,"exact module and full endpoints",r.module===m.module&&eq(r.endpoints,m.endpoints));
  for(const role of ["source","audit"]){
   const p=b[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
   const values=aliases.filter(k=>k in r).map(k=>r[k]);if("commit" in r[role])values.push(r[role].commit);
   C(id,role+" all declared origin aliases are exact commit strings",values.length>0&&values.every(v=>typeof v==="string"&&v===p.commit));
   C(id,role+" full path/bytes/SHA",r[role].path===p.path&&r[role].bytes===p.bytes&&r[role].sha256===p.sha256);
   const gs=["git_blob","git_blob_sha1"].filter(k=>k in r[role]).map(k=>r[role][k]);
   C(id,role+" every Git alias exact",gs.length>0&&gs.every(v=>v===p.git_blob));
  }
  C(id,"selected trimmed endpoint-map representation",r.source_review_representation==="standard-endpoint-maps-trimmed");
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
   C(id,"complete "+key+" map",r[key]&&!Array.isArray(r[key])&&eq(Object.keys(r[key]).sort(),[...m.endpoints].sort())&&eq(r[key],x[key]));
  C(id,"full source and audit raw equality",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&m.endpoints.every(n=>r.raw_public_types[n]===r.raw_expanded_types[n]));
  C(id,"numeric exact imported-type count",typeof r.explicit_imported_types==="number"&&Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===m.endpoints.length);
  C(id,"numeric full type and endpoint counts",Number.isInteger(r.full_type_count)&&Number.isInteger(r.full_endpoint_count)&&r.full_type_count===m.endpoints.length&&r.full_endpoint_count===m.endpoints.length);
  C(id,"complete argument order",eq(r.argument_order,x.argument_order));
  C(id,"complete caller counts",eq(r.explicit_argument_counts,x.explicit_argument_counts));
  C(id,"complete imported call expressions",eq(r.imported_callers,x.calls));
  C(id,"unchanged complete axiom-print inventories",eq(r.source_axiom_commands,m.source_axiom_commands)&&eq(r.audit_axiom_commands,m.audit_axiom_commands));
  C(id,"current independent count is not prior author count",r.checks_passed===sourceChecks.by_scope[id].passed+sourceChecks.by_scope.common.passed+sourceChecks.by_scope.dependency.passed&&r.author_checks_attributed_only===476);
  C(id,"shared checks not double-counted",r.checks_counting.unique_current_suite===319&&r.checks_counting.shared_common===59&&r.checks_counting.shared_dependency===12);
  C(id,"genuine reviewer and authorship disclosure",r.reviewer==="/root/v1_minimal_review"&&r.current_repair_author==="Native117 /root/native117_retry"&&r.reviewer_qualification.length>100);
  C(id,"explicit prior scope and unchanged public proof",r.reused_genuine_reviews.length===1&&r.public_proofs_literal===true&&r.changed_private_declarations.length===1&&r.source_byte_delta===87);
  C(id,"twelve substantive findings",r.findings_count===12&&r.findings.length===12&&r.findings.every(f=>f.finding.length>80));
  C(id,"native and global resolution remain unclaimed",r.lean_parse_verified===false&&r.kernel_verified===false&&r.axiom_output_observed===false&&r.original196_status==="UNDECIDED");
  C(id,"zero prohibited and replay actions",["lean_compiler_executions","native_processes","accepted_proof_replays","author_checker_executions","old_scalar_suites_executed","original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"].every(k=>r[k]===0));
 }
 return {schema:"p196-current-source-review-strict-report-checks-v1",checks_passed:checks.filter(x=>x.ok).length,checks_failed:checks.filter(x=>!x.ok).length,checks,native_execution:false};
}
module.exports={run};
