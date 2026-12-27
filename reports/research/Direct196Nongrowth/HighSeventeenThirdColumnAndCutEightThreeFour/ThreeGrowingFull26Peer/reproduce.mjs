import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 285486,
    "sha256": "b4f07ad4d5529e89354092d70df42017abb215a04a14718f0cb4f1b6feaaa36d",
    "git_blob": "377444547306b7c0051dfd0c27202707f2d2ae3a",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 39655,
    "sha256": "ad3793f7588f10047f29f86aad755fa9ab78a18876d68ae0fcc58c6cdaafceb3",
    "git_blob": "b6bfc02326ab05580aa218bc529946d3fd713468",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 109221,
    "sha256": "d7c2602aea2c5c7b02eb70ca2b32e83c6bc53bd3d869216157f6b35638890860",
    "git_blob": "79032ad2ed53edc8044b659c21362bdd5bcb30b4",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_three_growing_nine_small.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewThreeGrowingNineSmallFollowing;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
