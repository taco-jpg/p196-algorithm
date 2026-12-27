import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 851785,
    "sha256": "980ccf261204d0b184f31ac7d26e7814e999f2a94f1e245daa7d288bed6f029b",
    "git_blob": "42cf3179b3f1640af393f444562038b70bb42564",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 57484,
    "sha256": "0da3cf42aba20ba7bda1d1e829c295ca7c93e8f3fcfc9a451d4060802fd3731f",
    "git_blob": "ac13e81ee6a65aca7e6c2bf8f5fa66f62f554066",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 376297,
    "sha256": "179ee5ff6c7c0e69554213f4b9e3899b746c384a38b8334726e44c2d49566e00",
    "git_blob": "a4bf1220e9343129bfb4c50ec2abe33f75bb6759",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_after_nine.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenAfterNine;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
