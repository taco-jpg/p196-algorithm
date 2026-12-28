import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 326825,
    "sha256": "83568ef08aeeafd20f664a6e0f6b3724fbd367e33345d25300638d0fd55fd835",
    "git_blob": "d25fed918045696e56a9c54592db96fd20989eac"
  },
  "checker": {
    "bytes": 42024,
    "sha256": "10050cab0b852decfd087c777b3bd381c297799e8542f51a5de12f59428f5cf6",
    "git_blob": "6561b0285cdebfc5cfb986e8dd4bf59553646994"
  },
  "report": {
    "bytes": 1260763,
    "sha256": "548ff007ac6d898dd6df20944c827badde66efb97abff34c39a160749578f80c",
    "git_blob": "21eb77c3c55632fd79ad08b59451fd401f8ce780"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_reflected101_full30.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewReflected101Full30;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
