function checkSixEighteenReport(r,I,c,findings,H,U){
 const out=[],C=(name,pass)=>out.push({name,pass:!!pass}),same=U.same;
 C("native source-review schema",r.schema==="p196-independent-source-api-review-v1");
 C("native-pending pass status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("reviewed immutable pair",r.reviewed_commit===I.identity.pair);
 C("exact module",r.module==="P196.Actual196NongrowthAdjacency.SixEighteenNineIncomingProfile");
 C("one exact endpoint",same(r.endpoints,Object.keys(c.full_public_types))&&r.endpoints.length===1);
 for(const role of ["source","audit"]){
  const q=r[role],a=I[role],p=H(a.content);
  C(role+" exact paired origin",q.commit===I.identity.pair&&q.path===a.path);
  C(role+" complete byte count",q.bytes===p.bytes);
  C(role+" complete SHA256",q.sha256===p.sha256);
  C(role+" both Git aliases",q.git_blob===p.git_blob&&q.git_blob_sha1===p.git_blob);
 }
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])C("complete "+key,same(r[key],c[key]));
 C("full raw source/audit equality flag",r.raw_public_and_audit_byte_identical===true&&same(r.raw_public_types,r.raw_expanded_types));
 C("full trimmed source/audit equality flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&same(r.full_public_types,r.full_expanded_types));
 C("one complete imported type",r.explicit_imported_types===1);
 C("exact nine caller order",same(r.argument_order,c.argument_order)&&same(r.explicit_argument_counts,c.explicit_argument_counts)&&Object.values(r.explicit_argument_counts)[0]===9);
 C("actual direct imports",same(r.direct_imports,["P196.Foundations.LychrelDigitSums"])&&same(r.imports,r.direct_imports));
 C("actual fresh checker count",r.checks_passed===c.checks_passed&&r.checks_failed===c.checks_failed&&c.checks_failed===0&&r.checks===c.checks_passed);
 C("source and audit complete reads",r.source_read_completely===true&&r.audit_read_completely===true);
 C("no source blockers or corrections",r.blockers.length===0&&r.source_corrections_requested.length===0);
 C("native and parse status pending",r.native_acceptance===false&&r.lean_parse_verified===false&&r.observed_native_axioms===null);
 C("allowed axiom list",same([...r.expected_allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]));
 C("all actual findings preserved",r.mathematical_findings_count===findings.length&&same(r.mathematical_findings,findings));
 C("source and reviewer roles distinct",r.source_author==="R126 /root/earlier_witness_source"&&r.reviewer==="Incoming /root/incoming_repair_gate");
 C("shared preliminary work disclosed",r.independence_disclosure.includes("Root supplied")&&r.independence_disclosure.includes("No independent-discovery claim"));
 C("author result separate and not rerun",r.author_static_result.checks_passed===152&&r.author_static_result.rerun_in_this_review===false);
 C("author document tree exact and no invented commit",r.reviewed_author_documents.prepared_root_tree===I.identity.author_prepared_tree&&r.reviewed_author_documents.prepared_subtree===I.identity.author_subtree&&r.reviewed_author_documents.standalone_document_commit===null&&r.reviewed_author_documents.standalone_document_final===null&&r.reviewed_author_documents.complete_files===21);
 C("Foundation commit remains null",r.foundation_evidence.commit===null&&r.foundation_evidence.git_blob===I.foundation_retained_pin.git_blob);
 C("all restricted operations zero",Object.values(r.operations).every(x=>x===0));
 C("current fixed FIVE unchanged",r.selected_in_current_five===false);
 C("original196 remains undecided",r.original196_status==="UNDECIDED");
 return{schema:"p196-six-eighteen-nine-report-contract-v1",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}
