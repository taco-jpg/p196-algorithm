import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 273350,
    "sha256": "69b0295c141fa61bbf9f085077d1ae4c63eb67f3405b709229354398857f5c5f",
    "git_blob": "f4c7f4152e3ca912a69cd15bb042898e0d13be1a"
  },
  "checker": {
    "bytes": 30824,
    "sha256": "cb08b57b9426b0d85094257ba42348d826c173f1a45120cb72f4676e17bdfe2f",
    "git_blob": "0a328da76766f19467ac68562c0ae073fffea2d9"
  },
  "report": {
    "bytes": 107924,
    "sha256": "97d585df02aee173b202210a1e4750d3d16940dc9a6c6cd0bbb1c27c57a060e8",
    "git_blob": "ae813587e58ee67d10c5a841b3da6722ef7e08a4"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_four_small_point20.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewFourSmallPoint20;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
