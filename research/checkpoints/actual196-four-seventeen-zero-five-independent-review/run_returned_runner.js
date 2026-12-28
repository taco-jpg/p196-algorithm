function runReturnedTask46Review(files, referenceBodies) {
  function commonJS(code){const module={exports:{}};Function("module","exports",code)(module,module.exports);return module.exports;}
  const H=commonJS(files["hash_runtime.js"]).H;
  const checker=commonJS(files["check_review.js"]);
  const inputs=JSON.parse(files["INPUT_REFERENCES.json"]),report=JSON.parse(files["COMBINED_REVIEW.json"]);
  const result=checker.checkTask46Review(referenceBodies,inputs,H);
  const contract=checker.checkTask46Report(report,result,inputs,referenceBodies,H);
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const validations=[
    ["complete source result",same(result,JSON.parse(files["CHECK_RESULTS.json"]))],
    ["complete report-contract result",same(contract,JSON.parse(files["REPORT_CONTRACT_CHECKS.json"]))],
    ["zero independent and contract failures",result.checks_failed===0&&contract.checks_failed===0],
    ["same actual source authority",result.reviewed_commit===inputs.reviewed_commit&&report.reviewed_commit===inputs.reviewed_commit],
    ["native remains pending",result.native_acceptance===false&&contract.native_acceptance===false&&report.native_acceptance===false]
  ].map(([name,pass])=>({name,pass}));
  if(validations.some(x=>!x.pass))throw Error("Returned review reproduction mismatch: "+JSON.stringify(validations));
  return {schema:"p196-task46-returned-review-reproduction-v1",reviewed_commit:inputs.reviewed_commit,
    independent_checks_passed:result.checks_passed,report_contract_checks_passed:contract.checks_passed,
    reproduction_checks_passed:validations.length,total_checks_passed:result.checks_passed+contract.checks_passed+validations.length,
    checks_failed:0,complete_reference_count:inputs.reference_count,complete_reference_bytes:inputs.complete_reference_bytes,
    validations,native_acceptance:false,arithmetic_suites_executed:0,original_requests:0};
}
if(typeof module!=="undefined")module.exports={runReturnedTask46Review};
