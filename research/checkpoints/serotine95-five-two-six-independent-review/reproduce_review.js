function reproduceFiveTwoSixReview(files){
  const digests=new Function(files["streaming_digests.js"]+"\nreturn makeStreamingDigests;")()();
  const H=new Function("D",files["hash_text.js"]+"\nreturn hashText;")(digests),P=new Function(files["declarations.js"]+"\nreturn declarations;")();
  const equalPin=(text,p)=>{const q=H(text);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob;};
  const manifest=JSON.parse(files["REVIEW_INPUTS_MANIFEST.json"]);
  if(manifest.part_count!==manifest.ordered_parts.length)throw Error("Input-part cardinality mismatch");
  const parts=manifest.ordered_parts.map(p=>{const t=files[p.filename];if(typeof t!=="string"||!equalPin(t,p))throw Error("Input-part identity mismatch: "+p.filename);return t;});
  const whole=parts.join("");if(!equalPin(whole,manifest.whole))throw Error("Complete serialized input mismatch");
  const I=JSON.parse(whole),review=new Function(files["check_source.js"]+"\nreturn reviewFiveTwoSix;")(),current=review(I,H,P);
  const currentText=JSON.stringify(current,null,2)+"\n";if(currentText!==files["CHECK_RESULTS.json"]||current.checks_failed!==0)throw Error("Current independent-source reproduction mismatch");
  const report=JSON.parse(files["COMBINED_REVIEW.json"]),findings=JSON.parse(files["MATHEMATICAL_FINDINGS.json"]);
  const checkReport=new Function(files["check_report.js"]+"\nreturn checkFiveTwoSixReport;")(),contract=checkReport(report,I,current,findings,files,H);
  const contractText=JSON.stringify(contract,null,2)+"\n";if(contractText!==files["REPORT_CONTRACT_CHECKS.json"]||contract.checks_failed!==0)throw Error("Current report-contract reproduction mismatch");
  if(report.report_contract_checks.checks_passed!==contract.checks_passed||report.report_contract_checks.checks_failed!==contract.checks_failed)throw Error("Published report-contract count mismatch");
  return {schema:"p196-five-two-six-review-reproduction-v1",status:"CURRENT_SERIALIZED_REPRODUCTION_PASS",reviewed_commit:I.config.pair,source_checks_passed:current.checks_passed,source_checks_failed:current.checks_failed,report_contract_checks_passed:contract.checks_passed,report_contract_checks_failed:contract.checks_failed,input_parts:parts.length,whole_inputs:manifest.whole,source_results:H(currentText),report_results:H(contractText),combined_review:H(files["COMBINED_REVIEW.json"]),manual_findings:findings.findings.length,prior_unpublished_results_accumulated:false,author_checker_executions:0,native_actions:0,original_endpoint_actions:0,binary_reads:0,intake_actions:0,ref_mutations:0,scalar_census_invocations:0,accepted_proof_reexecutions:0};
}
