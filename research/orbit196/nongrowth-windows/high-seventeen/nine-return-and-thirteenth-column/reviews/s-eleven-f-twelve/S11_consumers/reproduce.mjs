import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 581814,
    "sha256": "0fbf3b0be36d5ab912a773d520d05772ff555c3d5ac1e864532f9976f2e08732",
    "git_blob": "1b0ce6f750a9c1f69976bb14140f3e32a513012f",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 40814,
    "sha256": "fd61100fc728b94ee10b98f8aeb5700e58383bf6b0d760e4b07e04e38f798790",
    "git_blob": "02a1eb3a0f88280c9554be144dcfa753bd3d2f36",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 227223,
    "sha256": "327d1fc8ed078fb8dc4b98d70b9288a4afc2c6e9a010a423990a3f3d29f04287",
    "git_blob": "927f110e4d31eb16318c864765c453ca83009e68",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_s11_consumers.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenS11Consumers;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
