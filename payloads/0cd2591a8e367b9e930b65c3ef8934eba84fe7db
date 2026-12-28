import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 275519,
    "sha256": "fe61973b8d470b67851ccb91e260f95a4725b5cf577bb13064d4b394cf3aa582",
    "git_blob": "3fb91c5f635988812e5a5b82fd99dec030431469"
  },
  "checker": {
    "bytes": 30173,
    "sha256": "dee833558daf9407585cfe5498ac03616a943d71b95b60381e6f24115e15aca8",
    "git_blob": "67be8ee1cf0da345503944d4e86f06f56a4a4ad7"
  },
  "report": {
    "bytes": 100652,
    "sha256": "23ea8d7f62fc906124545cfe06fc9e6d9035d2558ea95210d7bfcf630677d0dd",
    "git_blob": "11d118b649de1a1dab76f9e0a56b94d83f66cf89"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_four_eighteen_point20.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewFourEighteenPoint20;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
