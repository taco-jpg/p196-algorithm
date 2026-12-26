function reproduceReview(files) {
  const digests = Function(files["utilities/streaming_digests.js"] + ";return makeStreamingDigests();")();
  const hash = Function("D", files["utilities/hash_text.js"] + ";return hashText;")(digests);
  const parser = Function(files["utilities/lean_parser.js"] + ";return {declarations,explicitArguments,auditExamples};")();
  const input = JSON.parse(files["REVIEW_INPUTS.json"]);
  const sourceCheck = Function(files["check_source.js"] + ";return checkNineFourteenZero;")();
  const actual = sourceCheck(input, hash, parser);
  const expected = JSON.parse(files["STATIC_CHECKS.json"]);
  const reportCheck = Function(files["check_report_contract.js"] + ";return checkReport;")();
  const report = JSON.parse(files["COMBINED_REVIEW.json"]);
  const contract = reportCheck(report, input, actual);
  const expectedContract = JSON.parse(files["REPORT_CONTRACT_CHECKS.json"]);
  return {
    schema:"p196-independent-review-reproduction-v1",
    exact_source_checks:JSON.stringify(actual) === JSON.stringify(expected),
    exact_contract_checks:JSON.stringify(contract) === JSON.stringify(expectedContract),
    report_embedded_contract_exact:JSON.stringify(contract) === JSON.stringify(report.report_contract_checks),
    source_checks_passed:actual.checks_passed,
    source_checks_failed:actual.checks_failed,
    contract_checks_passed:contract.passed,
    contract_checks_failed:contract.failed,
    scalar_census_repeated:false,
    native_invocations:0,
    original_endpoint_requests:0,
    binary_reads:0,
    intake_or_validator_invocations:0,
    ref_mutations:0
  };
}
