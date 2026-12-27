import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 815413,
    "sha256": "3232f6dc7ce53af3b034e881bad23e1999020227904df54827f6450e7e39a4f8",
    "git_blob": "e235c38d13a78ce8be6c26b3aaf897353d85a392",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 37100,
    "sha256": "57f4d1fbf5c2c1657372eddb41c5a8a4963d89cf567b81feb1d40b9812e8edc5",
    "git_blob": "0c489c18aff283d7d4f82374807ddec78e1fa876",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 159005,
    "sha256": "6dcfde769bccf693fc36ba167e8f2208ce3236179d1c59f9a51dfe6e128bc630",
    "git_blob": "8a860b3d8c6d67252b2536371ec90f83ed60a2dd",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_one_four_consumers.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenOneFourConsumers;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
