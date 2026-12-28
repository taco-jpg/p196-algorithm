import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 1051734,
    "sha256": "fc11e146ff4da957c7f701f76dfe9b6d703b9c563d95115e913fd4dbab99a149",
    "git_blob": "6aa8d47d3f5ead2de365cb59746b03bbef3d6443",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 47321,
    "sha256": "83ae3df7d65ee4ebeac628761c1f06bc7e5a9456002c999b5cb2f9e8a46d2ae3",
    "git_blob": "486c073f27b738457207fcb7b14c498bdfd3244c",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 5426876,
    "sha256": "08aa1d756d69c534ffdb8f0a811f19b5c9ebcf78e9937078617264ce6cd498e9",
    "git_blob": "173afe070f355aa9e38f72702c8c36250e2024b9",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_one_four_five_fourteen_consumers.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewOneFourFiveFourteenConsumers;")();
const actual=JSON.stringify(review(JSON.parse(input)))+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
