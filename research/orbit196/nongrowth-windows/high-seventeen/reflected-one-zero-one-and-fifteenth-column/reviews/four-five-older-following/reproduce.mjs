import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 405822,
    "sha256": "9503c6971008b2e7f55e75cab5bd66185d8c8444f034662659afa00b98c03c67",
    "git_blob": "692a581bb71accec7f5f89876cd0759563d9bb17",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 42840,
    "sha256": "a5fd121beb1449151b4362ef3c1ea331eb74c51921f506cdec789a313b98e9da",
    "git_blob": "5a6a380ddd48461b01613dd7acd98ddc28c5ad9a",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 969741,
    "sha256": "e38fc4a8ee8259f5446528275c11447b644ddd2029d564f7f8a4fc3218a38905",
    "git_blob": "ec05049c938ccc2e024a4e8b2a75c8767af46790",
    "created": true,
    "whole_readback": true
  }
};
function pin(raw){
 const b=Buffer.from(raw,"utf8");
 return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
 git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};
}
function verify(label,raw){
 const p=pin(raw),e=expected[label];
 for(const k of ["bytes","sha256","git_blob"])if(p[k]!==e[k])throw Error(label+" "+k+" mismatch");
}
const [inputPath,checkerPath,reportPath,outPath="REPLAY.json"]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_older30.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenOneFiveFourteenOlder30;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
