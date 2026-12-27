function checkTenSeventeenFourReport(R,C,U,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=C.files["sources/TenSeventeenFourIncomingProfile.lean.txt"],A=C.files["sources/ImportedAudit.lean.txt"],P=U.declarations(S).filter(x=>!x.private)[0],E=U.audit(A)[0],M="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile",N=M+"."+P.name,commit="45679a7764e4958d70657375b9a877d7c5215218";
 add("native-compatible source review schema",R.schema==="p196-independent-source-api-review-v1");
 add("source/API pass native pending",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("actual current reviewed commit",R.reviewed_commit===commit);
 add("module and sole endpoint",R.module===M&&eq(R.endpoints,[N]));
 add("zero blockers and current failures",eq(R.blockers,[])&&R.checks_failed===0);
 add("no native acceptance inferred",R.native_acceptance===false&&R.lean_parse_verified===false);
 add("required full imported-type match flag",R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const [role,body,basename]of [["source",S,"TenSeventeenFourIncomingProfile.lean.txt"],["audit",A,"ImportedAudit.lean.txt"]]){
  const p=R[role],h=H(body);
  add(role+" exact paired origin",p.commit===commit&&p.path===C.prefix+"/sources/"+basename);
  add(role+" complete content pin",p.bytes===h.bytes&&p.sha256===h.sha256&&p.git_blob===h.git_blob);
  add(role+" required git_blob_sha1 alias",p.git_blob_sha1===h.git_blob);
 }
 add("source raw map exact",eq(R.raw_public_types,{[N]:P.raw_type}));
 add("audit raw map exact",eq(R.raw_expanded_types,{[N]:E.raw_type}));
 add("source trimmed map exact",eq(R.full_public_types,{[N]:P.raw_type.trim()}));
 add("audit trimmed map exact",eq(R.full_expanded_types,{[N]:E.raw_type.trim()}));
 add("public/imported byte identity",P.raw_type===E.raw_type&&R.raw_public_and_audit_byte_identical===true);
 add("one complete public endpoint",R.full_type_count===1&&R.explicit_imported_types===1);
 add("seven explicit callers exact",eq(R.argument_order,{[N]:["k","W","d","hcanon","h0","h1","h2"]})&&eq(R.explicit_argument_counts,{[N]:7}));
 add("1695/1689 type lengths exact",R.raw_type_bytes===1695&&R.trimmed_type_bytes===1689&&H(P.raw_type).bytes===1695&&H(P.raw_type.trim()).bytes===1689);
 const imports=S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 add("direct import maps exact",eq(R.imports,imports)&&eq(R.direct_imports,imports)&&imports.length===3);
 add("whole source and audit reads",R.source_read_completely===true&&R.audit_read_completely===true);
 add("audit namespace context explicitly checked",R.audit_importer_scope_checked===true&&eq(R.audit_required_namespaces,["DecimalDigits","FoldedDecimal","Lychrel196"]));
 add("both public axiom selectors exact",eq(R.source_axiom_commands,[N])&&eq(R.audit_axiom_commands,[N]));
 add("161 independently executed checks",R.checks_passed===161&&R.checks.length===161&&R.checks.every(x=>x.pass));
 add("17 substantive findings",R.mathematical_findings_count===17&&R.findings.length===17);
 add("source author and reviewer independence disclosed",eq(R.source_authors,["Root / R95"])&&R.reviewer.includes("R126")&&R.independence_disclosure.includes("custody assist"));
 add("source and audit unmodified",R.source_and_audit_changed_by_reviewer===false&&eq(R.source_corrections_requested,[]));
 add("pending literal donor status qualified",R.literal_private_reuse.count===14&&R.literal_private_reuse.native_acceptance===false&&R.literal_private_reuse.public_endpoint_imported===false);
 add("new private/public declaration partition exact",R.new_private_declarations.length===8&&R.declaration_count===23);
 add("all-times caller hypotheses exact",R.public_callers_supplied_clock===false&&R.public_callers_supplied_width===false&&R.all_times_public_interface===true);
 add("author42 separated from independent161",R.author_checks_attributed.checks_passed===42&&R.author_checks_attributed.independent_review_credit===false);
 add("85-object future context remains separate",R.object_readiness.required_accepted_closure===85&&R.object_readiness.current_fixed16_member===false&&R.object_readiness.old6_only_ready===false&&R.object_readiness.object_bodies_read===0);
 add("zero prohibited executions or custody actions",R.new_scalar_censuses===0&&R.accepted_proof_replays===0&&R.original_endpoint_requests===0&&R.native_actions===0&&R.ref_mutations===0);
 add("no overall196 claim",R.original196_status==="UNDECIDED");
 return{schema:"p196-r126-ten-seventeen-four-source-report-contract-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
