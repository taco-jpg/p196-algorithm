function checkReport(r, input, sourceChecks) {
  const checks = [], check = (name, passed) => checks.push({name, passed: !!passed});
  const ep = input.module + "." + input.endpoint;
  check("standard-schema", r.schema === "p196-independent-source-api-review-v1");
  check("source-api-pass-native-pending", r.status === "SOURCE_API_PASS_NATIVE_PENDING");
  check("exact-reviewed-pair", r.reviewed_commit === input.pair);
  check("module-and-single-endpoint", r.module === input.module && JSON.stringify(r.endpoints) === JSON.stringify([ep]));
  for (const role of ["source", "audit"]) {
    const p = input[role].pin, a = r[role], b = r[role + "_origin"];
    check(role + "-paired-origin", a.commit === input.pair && b.commit === input.pair && r[role + "_snapshot"] === input.pair);
    check(role + "-exact-path", a.path === input[role].path && b.path === a.path);
    check(role + "-hash-and-size", a.bytes === p.bytes && a.sha256 === p.sha256 && a.git_blob === p.git_blob);
    check(role + "-git-aliases", a.git_blob_sha1 === a.git_blob && b.git_blob_sha1 === a.git_blob && b.git_blob === a.git_blob);
  }
  check("complete-trimmed-type-maps", r.full_public_types[ep] === input.expected_public_raw_type.trim() && r.full_expanded_types[ep] === r.full_public_types[ep]);
  check("complete-raw-type-maps", r.raw_public_types[ep] === input.expected_public_raw_type && r.raw_expanded_types[ep] === r.raw_public_types[ep]);
  check("full-literal-audit", r.raw_public_and_audit_byte_identical === true && r.full_expanded_audit_matches_public_type_byte_for_byte === true && sourceChecks.full_public_type === sourceChecks.full_imported_type);
  check("explicit-nine-callers", r.explicit_argument_counts[ep] === 9 && r.public_argument_counts[ep] === 9);
  check("exact-caller-order", JSON.stringify(r.argument_order[ep]) === JSON.stringify(input.expected_argument_order));
  check("complete-source-and-audit-reads", r.source_read_completely === true && r.audit_read_completely === true);
  check("independent-check-totals", r.checks_passed === sourceChecks.checks_passed && r.checks_failed === 0 && sourceChecks.checks_failed === 0);
  check("thirteen-mathematical-findings", r.mathematical_findings_count === 13 && r.mathematical_findings.length === 13 && r.mathematical_findings.every(f => f.status === "PASS"));
  check("no-source-blocker-or-edit", r.blockers.length === 0 && r.source_corrections_requested.length === 0);
  check("fourteen-literal-private-donors", r.literal_private_donors.length === 14 && input.donor_names.length === 14);
  check("accepted-source-bound", r.accepted_donor_source.commit === input.accepted_donor_source.commit && r.accepted_donor_source.pin.git_blob === input.accepted_donor_source.pin.git_blob);
  check("saved-accepted-intake-bound", r.accepted_donor_intake.commit === input.accepted_donor_intake.commit && r.accepted_donor_intake.status === "PASS" && r.accepted_donor_intake.checks_passed === 291 && r.accepted_donor_intake.checks_failed === 0);
  check("foundation-only-import", JSON.stringify(r.direct_imports) === JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
  check("reviewer-and-source-author-distinct", r.reviewer.startsWith("R134 ") && r.source_author.startsWith("Root95 "));
  check("prior-participation-disclosed", r.independence_disclosure.includes("separate TenFourFive") && r.independence_disclosure.includes("unchanged-tree") && r.independence_disclosure.includes("did not author"));
  check("native-pending-not-inferred", r.native_acceptance === false && r.observed_native_axioms.length === 0);
  check("expected-axioms-only", JSON.stringify([...r.expected_allowed_axioms].sort()) === JSON.stringify(["Classical.choice", "Quot.sound", "propext"].sort()));
  check("no-runtime-or-census-action", ["scalar_census_invocations","original_endpoint_actions","binary_reads","archive_validator_actions","accepted_proof_reexecutions","native_actions","ref_mutations"].every(k => r[k] === 0));
  return {schema:"p196-independent-source-report-contract-checks-v1",passed:checks.filter(c => c.passed).length,failed:checks.filter(c => !c.passed).length,checks};
}
