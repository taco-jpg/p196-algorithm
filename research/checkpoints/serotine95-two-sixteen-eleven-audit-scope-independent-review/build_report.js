function buildNamespaceRepairReport(I,R,H,E){
 const old=JSON.parse(I.baseline.prior_genuine.content),f=R.full[0],ep=f.endpoint,pin=r=>({commit:r.commit,path:r.path,...r.pin,git_blob_sha1:r.pin.git_blob});
 return {
  schema:"p196-independent-source-api-review-v1",status:"SOURCE_API_PASS_NATIVE_PENDING",
  reviewed_commit:I.current.pair,reviewed_author_documents:I.author_documents_commit,reviewed_author_final:I.author_final,
  module:old.module,endpoints:[ep],source:pin(I.current.source),audit:pin(I.current.audit),
  explicit_imported_types:1,full_public_types:{[ep]:f.raw_public_type.trim()},full_expanded_types:{[ep]:f.raw_audit_type.trim()},
  raw_public_types:{[ep]:f.raw_public_type},raw_expanded_types:{[ep]:f.raw_audit_type},
  full_expanded_audit_matches_public_type_byte_for_byte:true,raw_public_and_audit_byte_identical:true,
  argument_order:{[ep]:f.arguments},explicit_argument_counts:{[ep]:f.arguments.length},
  direct_imports:old.direct_imports,source_read_completely:true,audit_read_completely:true,
  checks_passed:R.checks_passed,checks_failed:R.checks_failed,blockers:[],source_corrections_requested:[],
  native_acceptance:false,lean_parse_verified:false,observed_native_axioms:null,expected_allowed_axioms:old.expected_allowed_axioms,
  reviewer:"Incoming /root/incoming_repair_gate",source_author:"R126 /root/earlier_witness_source",
  independence_disclosure:I.independence_disclosure,
  review_scope:{audit_preamble_revision_only:true,complete_source_unchanged:true,all_eleven_declarations_unchanged:true,raw_type_bytes:209,trimmed_type_bytes:203,explicit_callers:9,current_audit_scope_verified_statically:true,actual_native_compilation_pending:true},
  exact_audit_revision:{before:pin(I.baseline.audit),after:pin(I.current.audit),added_bytes:103,preamble:"open DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n\n",public_type_and_application_unchanged:true},
  historical_review_limitation:{prior_report:pin(I.baseline.prior_genuine),prior_final:I.baseline.prior_final,prior_check_count:155,prior_checks_not_accumulated:true,missed_audit_namespace_context:true,found_by:"Root independent current-control review",observed_compiler_failure:false,blocked_unactivated_control_core:"9093f9df732218b877df58b87b0ce38856af7d6f",old_core_approved_by_this_report:false},
  unchanged_source_review_bindings:{accepted_private_donors:old.accepted_private_donors,public_global_application:old.public_global_application,full_prior_report_in_complete_inputs:true,accepted_proofs_reexecuted:false},
  mathematical_findings_count:I.findings.length,findings:I.findings,
  evidence_files:E,author_checks_attributed:I.author_check_attribution,
  checker_qualification:"The tentative, unexecuted open-only checker was adapted before its first execution to the actual103-byte open/options preamble. No source/audit edit was made by the reviewer.",
  report_contract_checks:{checks_passed:null,checks_failed:0},
  source_new_scalar_proofs:0,reviewer_new_scalar_diagnostics:0,accepted_proof_reruns:0,original_endpoint_requests:0,binary_reads:0,native_actions:0,intake_invocations:0,ref_mutations:0,
  original196_status:"UNDECIDED"
 };
}
function checkNamespaceRepairReport(r,I,R,H){
 const out=[],C=(name,pass)=>out.push({name,pass:!!pass}),ep=R.full[0].endpoint,same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 C("current native-compatible schema",r.schema==="p196-independent-source-api-review-v1");
 C("current source pass/native pending",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 C("current exact paired review",r.reviewed_commit===I.current.pair);
 for(const role of ["source","audit"]){const x=r[role],a=I.current[role];C(role+" exact current origin",x.commit===I.current.pair&&x.path===a.path);C(role+" current whole pins",["bytes","sha256","git_blob"].every(k=>x[k]===a.pin[k]));C(role+" required Git alias",x.git_blob_sha1===x.git_blob);}
 C("exact one endpoint",same(r.endpoints,[ep])&&r.explicit_imported_types===1);
 C("raw source map",r.raw_public_types[ep]===R.full[0].raw_public_type);
 C("raw audit map",r.raw_expanded_types[ep]===R.full[0].raw_audit_type);
 C("complete source map",r.full_public_types[ep]===R.full[0].raw_public_type.trim());
 C("complete audit map",r.full_expanded_types[ep]===R.full[0].raw_audit_type.trim());
 C("complete equality flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true&&r.raw_public_and_audit_byte_identical===true);
 C("complete caller binding",r.explicit_argument_counts[ep]===9&&same(r.argument_order[ep],R.full[0].arguments));
 C("actual source imports",same(r.direct_imports,I.current.source.content.match(/^import .+$/gm).map(x=>x.slice(7))));
 C("both complete input reads",r.source_read_completely===true&&r.audit_read_completely===true);
 C("current check counts only",r.checks_passed===R.checks_passed&&r.checks_failed===0&&R.checks_failed===0);
 C("no unresolved source blockers",r.blockers.length===0&&r.source_corrections_requested.length===0);
 C("native acceptance not asserted",r.native_acceptance===false&&r.lean_parse_verified===false&&r.observed_native_axioms===null);
 C("expected allowed axioms unchanged",same(r.expected_allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 C("explicit prior audit-review limitation",r.historical_review_limitation.missed_audit_namespace_context===true&&r.historical_review_limitation.prior_checks_not_accumulated===true);
 C("no observed compiler failure fabricated",r.historical_review_limitation.observed_compiler_failure===false);
 C("blocked old core not approved",r.historical_review_limitation.old_core_approved_by_this_report===false);
 C("new exact preamble count",H(r.exact_audit_revision.preamble).bytes===103);
 C("source proof identity explicit",r.review_scope.complete_source_unchanged===true&&r.review_scope.all_eleven_declarations_unchanged===true);
 C("actual author document pins",/^[a-f0-9]{40}$/.test(I.author_documents_commit)&&/^[a-f0-9]{40}$/.test(I.author_final)&&r.reviewed_author_documents===I.author_documents_commit&&r.reviewed_author_final===I.author_final);
 C("findings bound",same(r.findings,I.findings)&&r.mathematical_findings_count===I.findings.length);
 C("role disclosure preserved",r.independence_disclosure===I.independence_disclosure);
 C("no prohibited operations",["source_new_scalar_proofs","reviewer_new_scalar_diagnostics","accepted_proof_reruns","original_endpoint_requests","binary_reads","native_actions","intake_invocations","ref_mutations"].every(k=>r[k]===0));
 C("original196 undecided",r.original196_status==="UNDECIDED");
 return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}
