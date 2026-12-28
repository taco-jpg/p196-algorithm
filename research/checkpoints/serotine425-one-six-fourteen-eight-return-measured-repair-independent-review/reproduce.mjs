import {readFileSync} from "node:fs";
import {dirname,join,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {reviewTask33}=require("./check_review.js");
const {checkReport}=require("./check_report_contract.js");

// BEGIN_REPRODUCIBLE_CORE
export function reproduce(inputText, reportText, expectedSourceText, expectedContractText) {
  const input=JSON.parse(inputText), report=JSON.parse(reportText);
  const source=reviewTask33(input), contract=checkReport(report,input,source);
  if(source.checks_failed || contract.checks_failed) throw Error("independent review or report contract failed");
  if(JSON.stringify(source)!==JSON.stringify(JSON.parse(expectedSourceText)))throw Error("saved source checks mismatch");
  if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(expectedContractText)))throw Error("saved report checks mismatch");
  return {source_checks:source.checks_passed,report_contract_checks:contract.checks_passed,checks_failed:0,source_origin:report.source_origin,audit_origin:report.audit_origin,native_acceptance:false};
}
// END_REPRODUCIBLE_CORE

if(process.argv[1] && resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  const here=dirname(fileURLToPath(import.meta.url)), read=n=>readFileSync(join(here,n),"utf8");
  process.stdout.write(JSON.stringify(reproduce(read("INPUTS.json"),read("COMBINED_REVIEW.json"),read("REVIEW_CHECKS.json"),read("REPORT_CONTRACT_CHECKS.json")),null,2)+"\n");
}
