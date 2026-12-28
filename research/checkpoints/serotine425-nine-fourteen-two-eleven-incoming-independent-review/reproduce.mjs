import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {checkReview}=require("./check_review.js");
const {checkReportContract}=require("./check_report_contract.js");
const {H}=require("./hash_runtime.js");
export function reproduceTexts(inputText,unionText,reportText){
 const inputs=JSON.parse(inputText),report=JSON.parse(reportText);
 const source=checkReview(inputs,unionText,H);
 const contract=checkReportContract(report,inputs,source,H);
 return {source,contract,checks_passed:source.checks_passed+contract.checks_passed,
   checks_failed:source.checks_failed+contract.checks_failed,
   native_acceptance:false,scalar_census_replayed:false};
}
if(typeof process!=="undefined"&&process.argv[1]?.endsWith("reproduce.mjs")){
 const read=n=>fs.readFileSync(new URL(n,import.meta.url),"utf8");
 const result=reproduceTexts(read("REVIEW_INPUTS.json"),read("inputs/PROVIDER_UNION123.json"),read("COMBINED_REVIEW.json"));
 process.stdout.write(JSON.stringify(result,null,2)+"\n");
 if(result.checks_failed)process.exitCode=1;
}
