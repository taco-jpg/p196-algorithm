import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 849625,
    "sha256": "2a00b4903b53cb111037746d1b842d4ade157c87a3f0eac86d451c74785ebf6c",
    "git_blob": "436bf0086e9ca1baa999c768f6c1733fe835f114",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 57795,
    "sha256": "6a7f68ae5f6bc44c0599d845909a9ec684180a3e386da6ff4081dd80e28f0046",
    "git_blob": "41aee4afa9a712c74ed06deb9fb512627dafc1cc",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 433576,
    "sha256": "409e92706379e0c290918db406d8a85febcd30e8831cc23b62e82116893d05e7",
    "git_blob": "8dac9234f4e07b879d17157b1737b3a631646503",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_one_branch.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenOneBranch;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
