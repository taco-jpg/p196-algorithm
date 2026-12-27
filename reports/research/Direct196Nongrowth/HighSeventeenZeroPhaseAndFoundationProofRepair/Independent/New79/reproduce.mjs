import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 374190,
    "sha256": "6b1b3e74c928162b73ee75532f3b915f27a686f24f83916c6d88d5be195e474f",
    "git_blob": "392e6b880dc47791244ca1f3131bc2ef802affc2",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 44968,
    "sha256": "f32ce346b88669ba7453f971b08c19e7539716078d90618900acd31f0fe7320f",
    "git_blob": "d46c8b60a98d82b9768963f64feebcbd3a345e50",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 268348,
    "sha256": "bc80ff0d6aa8777449b5d8437d4325851885b5f74da03389062c03b9e9d5c321",
    "git_blob": "4ff086aa7c1ec15c685b7572ebef968f0ecbfad7",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_one_four79.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenOneFour79;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
