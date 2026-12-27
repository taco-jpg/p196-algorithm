import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 1115997,
    "sha256": "059e97ec3384c0e31a2951bdde90ea47d235f1816640f3ecaa8489ea201f709a",
    "git_blob": "523173edbae69a87b1ecd12e3843b39ba03ac34a",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 29195,
    "sha256": "3420afd204316359982e2eced07036d2e1b7d60029b9722aead77069544e0fb1",
    "git_blob": "6cf0317bdb2ab7cc947b9b83a10c10ee4ac721ef",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 450852,
    "sha256": "9c6edb3fe38bccfac85ab2f7ad5d2be182b6ea176472a7f0db9f3f24a37b3234",
    "git_blob": "d8f8bad61c1d2a9f713129322c05e87ca3ea462b",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_seventeen_small_phase.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewSeventeenSmallPhase;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,counts:r.counts,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
