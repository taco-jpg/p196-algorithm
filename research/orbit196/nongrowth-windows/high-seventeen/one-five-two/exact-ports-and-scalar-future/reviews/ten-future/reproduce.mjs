import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 303440,
    "sha256": "f5126bad8d2099a48f3a2c95e01f160ef58319977bc0587e3c255a2421754fcf",
    "git_blob": "da11ad2af7310b1c6a64c33c1f9b3fe8228f5b76"
  },
  "checker": {
    "bytes": 51308,
    "sha256": "5327a125c70a2c7a63abbc8b42f8bc59ead37c2d8becedf1f8978b430db85c19",
    "git_blob": "6d966ea0ab7d3514a27ab2866505c42d0955d3e9"
  },
  "report": {
    "bytes": 747733,
    "sha256": "83eb0265b2818d99e1b0c0fc3b3426717731f735f211537c4a35e8147372e9f7",
    "git_blob": "9cd594fc85b2ef6bc68ca10a927fabc597108f99"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_ten_future_repair.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewTenFutureProofRepair;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
