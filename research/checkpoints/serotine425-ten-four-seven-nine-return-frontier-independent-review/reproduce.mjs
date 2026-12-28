import { readFileSync } from "node:fs";
const H=new Function(readFileSync("hash_runtime.js","utf8")+";return H;")();
const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const text=readFileSync("REVIEW_INPUTS.json","utf8");
const manifest=JSON.parse(readFileSync("REVIEW_INPUTS_MANIFEST.json","utf8"));
if(!samePin(H(text),manifest.primary)) throw Error("Primary complete input pin");
const input=JSON.parse(text);
for(const [id,ref] of Object.entries(input.references)) if(ref.external_file) {
  if(Object.prototype.hasOwnProperty.call(ref,"content")) throw Error("Ambiguous external input");
  const body=readFileSync(ref.external_file,"utf8");
  const pin=manifest.external_inputs.find(x=>x.reference_id===id&&x.path===ref.external_file);
  if(!pin||!samePin(H(body),pin)||!samePin(H(body),ref.hash)) throw Error("External complete input pin");
  ref.content=body;
}
if(!samePin(H(JSON.stringify(input,null,2)+"\n"),manifest.assembled)) throw Error("Assembled complete input pin");
const check=new Function(readFileSync("check_review.js","utf8")+";return checkReview;")();
const result=check(input,H);
if(JSON.stringify(result,null,2)+"\n"!==readFileSync("CHECK_RESULTS.json","utf8")) throw Error("Current source/API result mismatch");
const report=JSON.parse(readFileSync("COMBINED_REVIEW.json","utf8"));
const documents={};
for(const path of ["MATHEMATICAL_REVIEW.md","REVIEWER_QUALIFICATION.json","REVIEWER_CORRECTIONS.json"]) documents[path]=readFileSync(path,"utf8");
const checkContract=new Function(readFileSync("check_report_contract.js","utf8")+";return checkReportContract;")();
const contract=checkContract(report,input,result,documents,H);
if(JSON.stringify(contract,null,2)+"\n"!==readFileSync("REPORT_CONTRACT_RESULTS.json","utf8")) throw Error("Current report-contract result mismatch");
console.log(JSON.stringify({schema:"p196-task44-whole-returned-review-reproduction-v1",source_review:result,report_contract:contract,checks_passed:result.checks_passed+contract.checks_passed,checks_failed:result.checks_failed+contract.checks_failed,native_acceptance:false},null,2));
process.exitCode=result.checks_failed+contract.checks_failed?1:0;
