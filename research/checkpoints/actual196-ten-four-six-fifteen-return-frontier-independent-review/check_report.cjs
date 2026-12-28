"use strict";
function checkTask52Report(report,manifest,texts,expected,U,H){
 const checks=[],check=(id,p)=>checks.push({id,pass:Boolean(p)}),eq=(a,b)=>JSON.stringify(U.stable(a))===JSON.stringify(U.stable(b)),E=U.extractNative119(texts.source,texts.audit,manifest.module),origins=Object.fromEntries(manifest.references.map(x=>[x.name,x]));
 check("report.standard-schema",report.schema==="p196-independent-source-api-review-v1");
 check("report.source-pending-status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false&&report.lean_parse_verified===false&&report.kernel_verified===false);
 check("report.actual-source",report.reviewed_commit===manifest.source_core&&report.source_author_final===manifest.author_final);
 check("report.module-endpoints",report.module===manifest.module&&eq(report.endpoints,Object.keys(E.raw_public_types)));
 for(const role of ["source","audit"]){
  const p=origins[role],aliases=[role+"_origin_commit",role+"_origin"],entry=report[role];
  check(role+".commit-string-aliases",aliases.every(k=>typeof report[k]==="string"&&report[k]===p.commit)&&entry.commit===p.commit);
  check(role+".complete-path",entry.path===p.path&&report[role+"_origin_path"]===p.path);
  check(role+".complete-file-pin",["bytes","sha256","git_blob"].every(k=>entry[k]===H(texts[role])[k]&&entry[k]===p[k]));
 }
 check("report.exact-numeric-counts",report.explicit_imported_types===4&&report.full_type_count===4&&report.full_endpoint_count===4);
 for(const key of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"]){
  check("report.exact-map-keys."+key,eq(Object.keys(report[key]),report.endpoints));
  for(const e of report.endpoints)check("report.map."+key+"."+e,report[key][e]===E[key][e]);
 }
 check("report.expanded-equality",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&eq(E.full_public_types,E.full_expanded_types));
 check("report.caller-vectors",eq(report.argument_order,E.argument_order)&&eq(report.explicit_argument_counts,E.explicit_argument_counts));
 check("report.current-positive-checks",report.checks_passed===expected&&expected>0&&report.checks_failed===0&&eq(report.blockers,[]));
 check("report.findings",report.findings.length===14&&report.findings_count===14&&new Set(report.findings.map(x=>x.id)).size===14);
 check("report.independent-author",report.reviewer==="Native117 /root/native117_retry"&&report.source_author==="R134 /root/verification_access"&&report.reviewer!==report.source_author);
 check("report.complete-parent-extension",report.parent_type_preservation.parent_raw_bytes===4596&&report.parent_type_preservation.current_raw_bytes===9032&&report.parent_type_preservation.added_bytes===4436&&report.parent_type_preservation.unique_reversible_frame===true);
 check("report.residuals-kept",report.residual_obligations.remaining_branches.length===2&&report.original196_status==="UNDECIDED");
 check("report.no-unobserved-axioms",report.axiom_output_observed===false&&eq(report.observed_axioms,[]));
 for(const k of ["original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"])check("report.operation."+k,report[k]===0);
 check("report.no-old-suites",report.scalar_diagnostics_executed===false&&report.old_proof_suites_executed===false&&report.author_evidence_attributed_only.rerun===false);
 return {schema:"p196-task52-standard-report-contract-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkTask52Report};
