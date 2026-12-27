import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 566180,
    "sha256": "7a7913571d5709ea4c97a722f2b021dc44ba53970269a88d8ed621b4d5edb6ef",
    "git_blob": "3ab6e37594f39740e1f4be9828f6139c25e876be",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 44297,
    "sha256": "b7aae452937967e61a2b7277f2be098c6109d047490be389aed48ad3d2ca94e8",
    "git_blob": "9472c0e055a4fff1cfe43fa88a9dc0e42a1ae709",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 275901,
    "sha256": "6b2403252db33e3774b3df538e9958b029d98e522d0743707aed1b992638c56f",
    "git_blob": "90fcd4140b59e4851d5d130f431cbaa71442b05f",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_twelfth_corridor.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenTwelfthCorridor;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
