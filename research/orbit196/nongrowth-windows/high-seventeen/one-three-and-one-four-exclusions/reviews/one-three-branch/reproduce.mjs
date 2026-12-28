import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 393398,
    "sha256": "cc06ce10eabfaee28a3461e2b18eb5163a3bc9f189686ab6fcb925aa9a19c085",
    "git_blob": "b46f83a496dcfafc3b846d97516e427a4599d7bf",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 47255,
    "sha256": "7e37b96228cc92fc002afa2a594c4a992b3c25dadb60d7415169ac49263fe16b",
    "git_blob": "3c36412cb1af1b3572ad1b60441c047be69046a6",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 242008,
    "sha256": "8a3baa3de341bd50bfec0afcc0bda3468e483b9cff50781fd45ecf6b59192d48",
    "git_blob": "d2418b15dc6c7f317229a835c1c2bd3b164265e9",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_one_three77.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenOneThree77;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
