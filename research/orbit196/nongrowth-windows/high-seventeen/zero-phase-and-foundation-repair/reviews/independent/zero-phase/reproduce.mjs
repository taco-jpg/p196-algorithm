import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 346757,
    "sha256": "afedba2f1bb799cb1eb4ff285377cf1304806bcd9369ade5c328c883cb22083a",
    "git_blob": "2725cd103074a133681c12f6df8a7e4707ec5fc0",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 38917,
    "sha256": "15c8c649572f498887769e2b228ef55866bad53664447bcdf7b362906a06518e",
    "git_blob": "6d9fd7592615ad66b30b9ee90ca3a432facabc5b",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 196168,
    "sha256": "85e2eb627e451cee9439a9ebe267eba46ec13b9e4027eefab6455d922cd4661e",
    "git_blob": "b6f6d5d1a4f71fc64a1c66ac08cf4cfe84c3e5d2",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_one_four_four_small.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenOneFourFourSmall;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
