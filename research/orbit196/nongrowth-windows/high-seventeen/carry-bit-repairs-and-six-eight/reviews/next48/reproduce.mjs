import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 86867,
    "sha256": "389d855a37c303424734fb92fdadad8c502ccff4367d7d82f7c94ba512ad64b9",
    "git_blob": "55fac609a4744bfe5a5533bc2bf170b9783ecea0"
  },
  "checker": {
    "bytes": 27279,
    "sha256": "a9ba58598cee3044f4dc362258c8c7af74ffba13b96169ae6b1811cbe7515a86",
    "git_blob": "751990069010f57f5dffc5d096e12a936700cf11"
  },
  "report": {
    "bytes": 111239,
    "sha256": "e7471d906c204a61090e2f44fccb6c517271843ccd6ba81bb588fec476561791",
    "git_blob": "2f806d6034b27edccdb157165e149de703605b0f"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_next48_four_carry_delta.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewNext48FourCarryDelta;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
