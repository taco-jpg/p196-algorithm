import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const here=path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(here,n),"utf8");
const U=new Function(read("evidence_utilities.js")+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
const verify=new Function(read("verify_source_review.js")+"\nreturn verifyElevenNineSource;")();
const contract=new Function(read("verify_report_contract.js")+"\nreturn verifyElevenNineReport;")();
const I=JSON.parse(read("REVIEW_INPUTS.json")),report=JSON.parse(read("COMBINED_REVIEW.json")),result=verify(I,U,G);
const checks=contract(report,result);
if(JSON.stringify(result.checks)!==JSON.stringify(report.checks))throw Error("source check reproduction mismatch");
if(JSON.stringify(checks)!==JSON.stringify(report.report_contract_checks))throw Error("report contract reproduction mismatch");
for(const [name,p]of Object.entries(report.verification_files)){
 const b=U.utf8encode(read(name)),h=G.gitCreate(b.length);G.update(h,b);
 if(b.length!==p.bytes||U.sha256(b)!==p.sha256||G.finish(h)!==p.git_blob)throw Error("verification file mismatch: "+name);
}
console.log(JSON.stringify({source_checks:result.checks.length,report_contract_checks:checks.length,failures:0,native_executions:0,original_requests:0}));
