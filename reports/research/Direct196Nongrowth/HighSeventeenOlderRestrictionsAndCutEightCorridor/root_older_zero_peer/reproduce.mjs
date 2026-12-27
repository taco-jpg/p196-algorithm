import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 317920,
    "sha256": "c047bbf6d94b853898e0ac08c153f8fb79000418b4207dc012dd0436854ccb27",
    "git_blob": "1ff5dbd4c2ad40c376588aec1c3da4ccff34f7ea",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 41047,
    "sha256": "a22de478f71f933961662af670336d8d8c71c793a5922805e50b520e243271fc",
    "git_blob": "80aa35db373b887ea1ba3a690b41d204b976ff37",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 231815,
    "sha256": "a022816ab7e0c3f787a122be5ded9c9a78a906cc6178eaf6aff592a8d20339cb",
    "git_blob": "8a5bb7cd86555a90fa3465c09212978a41c43c59",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_older_adjacent_zero_ray.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewOlderAdjacentZeroRay;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
