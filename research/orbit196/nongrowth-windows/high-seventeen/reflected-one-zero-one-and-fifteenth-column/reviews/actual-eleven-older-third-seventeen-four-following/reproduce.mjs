import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 1433470,
    "sha256": "475700cb07ff0cd9b73a4e2ff3a10e1a454e88f02d7bcdc646139a8d53248b28",
    "git_blob": "e8b2521085aed567777b9744cf07e8ce31d00a20",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 42677,
    "sha256": "927f117f8c069a09b6fadc3963e0dda06c528de30296671ffd69d14c41bdd77f",
    "git_blob": "d673c3f49c5a292ef9b67df039bfe568a798c180",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 374939,
    "sha256": "4d5d149896b27b9e48d679387635f80c247dd524082ac9d44336ee5a407dbb31",
    "git_blob": "e18ff89e5ffb9beae69073e58a166edafa375c73",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_nine_arm_actual24.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewNineArmActual24;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
