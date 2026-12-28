function checkReport(report, input, reviewed) {
  const rows=[];const check=(id,p)=>rows.push({id,pass:p===true});const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("standard schema",report.schema==="p196-independent-source-api-review-v1");
  check("exact source-only genuine status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false);
  check("zero source/API blockers",report.checks_failed===0&&Array.isArray(report.blockers)&&report.blockers.length===0);
  check("reviewed snapshot is exact source",report.reviewed_commit===input.refs.current_source.ref);
  check("module exact",report.module===reviewed.module);
  check("endpoint order exact",same(report.endpoints,reviewed.endpoints));
  for(const role of ["source","audit"]){
    const ref=input.refs[role==="source"?"current_source":"original_audit"];
    const keys=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
    const vals=keys.filter(k=>Object.prototype.hasOwnProperty.call(report,k)).map(k=>report[k]);
    if(Object.prototype.hasOwnProperty.call(report[role],"commit"))vals.push(report[role].commit);
    check(role+" all origin aliases are exact commit strings",vals.length>0&&vals.every(x=>typeof x==="string"&&x===ref.ref));
    check(role+" exact original path",report[role].path===ref.path);
    check(role+" exact size/SHA",report[role].bytes===ref.hash.bytes&&report[role].sha256===ref.hash.sha256);
    const blobs=["git_blob","git_blob_sha1"].filter(k=>Object.prototype.hasOwnProperty.call(report[role],k)).map(k=>report[role][k]);
    check(role+" all Git aliases exact",blobs.length>0&&blobs.every(x=>x===ref.hash.git_blob));
  }
  check("whole full audit equality declared",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
  check("standard trimmed map representation",report.source_review_representation==="standard-endpoint-maps-trimmed");
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
    check(key+" exact complete endpoint map",report[key]!==null&&!Array.isArray(report[key])&&same(report[key],reviewed[key]));
  }
  check("exact numeric imported type count",Number.isInteger(report.explicit_imported_types)&&report.explicit_imported_types===4);
  check("exact numeric full counts",Number.isInteger(report.full_type_count)&&report.full_type_count===4&&Number.isInteger(report.full_endpoint_count)&&report.full_endpoint_count===4);
  check("all argument counts",same(report.explicit_argument_counts,reviewed.explicit_argument_counts));
  check("all caller vectors",same(report.argument_order,reviewed.argument_order));
  check("genuine checks attributed only to own run",report.checks_passed===reviewed.checks_passed&&report.checks_failed===reviewed.checks_failed);
  check("source author separated",report.authorship_disclosure.repair_author!==report.authorship_disclosure.reviewer&&report.authorship_disclosure.reviewer_authored_repair===false);
  check("actual author final exact",report.source_author_final===input.metadata.author_final.sha);
  check("all four source print commands",same(report.source_axiom_commands,reviewed.endpoints));
  check("all four audit print commands",same(report.audit_axiom_commands,reviewed.endpoints));
  check("only two changed private bodies",same(report.changed_private_bodies_reviewed,reviewed.changed_private_declarations));
  check("all public proofs unchanged",report.complete_public_proofs_unchanged===4&&report.unchanged_complete_declarations===24&&report.unchanged_headers===26);
  check("native and elaboration remain pending",report.lean_parse_verified===false&&report.observed_current_axioms===null);
  check("no source or audit mutation by reviewer",report.reviewer_changed_source===false&&report.reviewer_changed_audit===false);
  check("author checks remain separately attributed",report.author_checks_attribution.current_author_source_checks===200&&report.author_checks_attribution.current_author_api_checks===57);
  check("old suites and original operations zero",Object.entries(report.operations).every(([k,v])=>k==="saved_derived_diagnostic_reads"?v===1:v===0));
  check("complete substantive findings",report.findings.length===12&&report.findings_count===12&&report.findings.every(x=>x.id&&x.title&&x.finding.length>120));
  check("current literal adapter authority",report.strict_adapter.commit===input.refs.strict_adapter.ref&&report.strict_adapter.path===input.refs.strict_adapter.path&&report.strict_adapter.git_blob===input.refs.strict_adapter.hash.git_blob);
  return {schema:"p196-independent-report-contract-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,rows,python_adapter_executed:false,qualification:"Exact report-field checks corresponding to the separately read literal strict adapter; no native gate or Python runtime invocation."};
}
module.exports={checkReport};
