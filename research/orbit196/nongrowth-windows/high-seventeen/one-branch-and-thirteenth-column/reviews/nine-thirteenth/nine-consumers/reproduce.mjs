import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 599616,
    "sha256": "1f21da080a4430324666b0d81d557e5e389282b20f05c757fa8a347fe5af9d57",
    "git_blob": "ed79b63ee730d10364cf4a31d42dc09f829720dc",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 32939,
    "sha256": "b32e06ee8fe12c798effdef5dc747cfa222dda0fd97d87b7cad0dc19b3d49935",
    "git_blob": "0070bf2cdee9d86f0391158f031574e8c8d0f2a6",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 207696,
    "sha256": "827ae7da58cb1d7a64a37966faa581fe2651b2e1b61ceb7ef510b869f285ba63",
    "git_blob": "80b4e0a6d5a1cd79c36ba681850175f9ee7488fb",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_nine_return_consumers.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenNineReturnConsumers;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
