import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 1497377,
    "sha256": "305b2c8273e4fa7bc371cce29054501e821f335b6110126306452c6b31a19e3e",
    "git_blob": "917be4244f15602274f5ba89fb7d0b1a58186173",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 46416,
    "sha256": "91b90c1ce9527ec63c64c08438db025353badb3b42f425f88faa316dd3523d4a",
    "git_blob": "caa4e5bee4c6027a9dbf9a3494c05ae0a8f68387",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 367311,
    "sha256": "65b67a71d02d4ef40bd429efba6ed43af1e4f53a3eeaab558a7c801d4c765f8e",
    "git_blob": "703aeeb5d5f76a128596c21cdde7fcebb2f90594",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_cut8_successors.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewCutEightSuccessors;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
