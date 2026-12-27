import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 345811,
    "sha256": "b9751caccf46ca1a9bc2142ebd46a210186a1df493a863b3540bbc5b55e541f8",
    "git_blob": "5e68f365ea897e9c9497bd7f2e49c42f11bbf484",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 37901,
    "sha256": "be179ba060520177fa170405190c245ea5453273648e040b7548be0b3b5c2614",
    "git_blob": "7da68a1a5c82962a82429f709b1747f24ca3f0b3",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 487691,
    "sha256": "971b5cf244b7c605d1970ec2aee1caa196f707f55a78be09b5222807fbddc8a4",
    "git_blob": "ed08e89613522c36c637f9dd1d5e8d4027452a55",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_ninth_seven_zero.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewNinthSevenZero;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
