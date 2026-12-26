function checkFiveTwoSixReport(r,I,results,findings,files,H){
  const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
  const stable=v=>JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(stable(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(stable(v[k]))]))):v),eq=(a,b)=>stable(a)===stable(b);
  const module="P196.Actual196NongrowthAdjacency.FiveTwoSixAffineIncomingProfile",ep=module+".actual196_five_two_six_affine_incoming_profile",foundation="P196.Foundations.LychrelDigitSums";
  add("standard source/API schema",r.schema==="p196-independent-source-api-review-v1");
  add("standard source/API pass with native pending",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
  add("exact paired reviewed commit",r.reviewed_commit===I.config.pair);
  add("exact module and one endpoint",r.module===module&&eq(r.endpoints,[ep]));
  for(const role of ["source","audit"]){
    const x=r[role],actual=I[role],p=H(actual.content);
    add(role+" actual paired origin",x.commit===I.config.pair&&x.path===actual.path);
    add(role+" complete byte SHA and Git pins",x.bytes===p.bytes&&x.sha256===p.sha256&&x.git_blob===p.git_blob&&x.git_blob_sha1===p.git_blob);
  }
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add("complete "+key,eq(r[key],results[key])&&Object.keys(r[key]).length===1);
  add("full raw source/audit equality",r.raw_public_types[ep]===r.raw_expanded_types[ep]);
  add("full trimmed source/audit equality",r.full_public_types[ep]===r.full_expanded_types[ep]);
  add("required complete audit equality flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  add("raw audit equality flag",r.raw_public_and_audit_byte_identical===true);
  add("exact thirteen-caller order",eq(r.argument_order,results.argument_order)&&r.argument_order[ep].length===13);
  add("exact argument counts",eq(r.explicit_argument_counts,results.explicit_argument_counts));
  add("exact raw/trim bytes",H(r.raw_public_types[ep]).bytes===956&&H(r.full_public_types[ep]).bytes===950);
  add("Foundation-only direct imports",eq(r.direct_imports,[foundation])&&eq(r.imports,[foundation]));
  add("current fresh source-check count",r.checks_passed===results.checks_passed&&r.checks_passed===289);
  add("zero current source-check failures",r.checks_failed===results.checks_failed&&r.checks_failed===0);
  add("no source blockers or corrections",r.blockers.length===0&&r.source_corrections_requested.length===0);
  add("all eighteen manual findings",r.mathematical_findings_count===18&&findings.findings.length===18&&findings.findings.every(x=>x.status==="PASS"));
  add("no native acceptance",r.native_acceptance===false);
  add("no Lean parse claim",r.lean_parse_verified===false);
  add("no observed native axiom claim",r.observed_native_axioms===null);
  add("expected allowed axiom set",eq([...r.expected_allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]));
  add("complete source and audit reads",r.source_read_completely===true&&r.audit_read_completely===true);
  add("actual source and review roles",r.source_author==="R134 /root/verification_access"&&r.reviewer==="Incoming /root/incoming_repair_gate");
  add("shared mathematics disclosure",r.independence_disclosure.includes("Root")&&r.independence_disclosure.includes("R134")&&r.independence_disclosure.includes("R126")&&r.independence_disclosure.includes("not an independent discovery"));
  add("exact source-author document identities",r.candidate_documentation.commit===I.config.docs&&r.candidate_documentation.final===I.config.final&&r.candidate_documentation.source_audit_unchanged===true);
  add("twelve literal private donors",r.literal_private_donor_count===12);
  add("weaker helper distinguished from literal reuse",r.width_helper_adaptation.literal_accepted_reuse===false&&r.width_helper_adaptation.exact_reversible_frames===4);
  add("prior reset checks not accumulated",r.runtime_recovery.prior_results_in_current_total===false&&r.runtime_recovery.current_checks_reproduced_from_serialized_inputs===true);
  add("current checks separate from author checks",r.author_checks_attributed===200&&r.author_checker_executions===0);
  add("no scalar enumeration",r.scalar_census_invocations===0&&r.no_scalar_census===true);
  add("no accepted proof reexecution",r.accepted_proof_reexecutions===0);
  add("no original or binary action",r.original_endpoint_actions===0&&r.binary_reads===0);
  add("no native ref intake or validator action",r.native_actions===0&&r.ref_mutations===0&&r.intake_actions===0&&r.archive_validator_actions===0);
  add("P196 undecided and fixed six unchanged",r.original196_status==="UNDECIDED"&&r.selected_in_current_fixed_six===false);
  add("complete evidence pins",r.evidence_files.length>=8&&r.evidence_files.every(x=>{const t=files[x.filename];if(typeof t!=="string")return false;const p=H(t);return p.bytes===x.bytes&&p.sha256===x.sha256&&p.git_blob===x.git_blob;}));
  add("current input whole binding",eq(r.complete_review_inputs,JSON.parse(files["REVIEW_INPUTS_MANIFEST.json"]).whole));
  return {schema:"p196-source-api-report-contract-results-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
