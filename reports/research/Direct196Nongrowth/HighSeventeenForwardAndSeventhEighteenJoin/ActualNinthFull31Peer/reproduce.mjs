import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 1937586,
    "sha256": "d3df69de0e42d94c45c935a141e1568fea725d8285ae4521141536d81a9e80c4",
    "git_blob": "0f0aa6b7fe2d2818c9a05c15a7041878646de314",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 61580,
    "sha256": "028e9fe3596ce1f8226f2eca1b2f787748d457a31e1e0596d32d3c9bfc6c615a",
    "git_blob": "4c354e4f0addd104fb2edf7931fec4ebbf8b809a",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1233136,
    "sha256": "4ce9e920c9de5f13efb030382876802d03cc0e7824d230037a4d670ce10b276a",
    "git_blob": "c212283cb777bb500eb9d2c54c03a0d70f4fe2ff",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_actual_seventeen_small_ports.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewSeventeenSmallActualDeltas;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,counts:r.counts,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
