import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 278352,
    "sha256": "1d7425c9fb1c96c879ce55db54ce132e3329599ecb5c22fc526a1ee4124933ca",
    "git_blob": "2384878c8911ef485f5f1692c2d3e70ccf6c6f8c"
  },
  "checker": {
    "bytes": 43329,
    "sha256": "132885aea69c947cdb4da450f89ee4ae1139ba6bde62be0e055ef9e6bfe9cb2c",
    "git_blob": "f71db1251d7d5a3d36d080a2ddccb4c402de2866"
  },
  "report": {
    "bytes": 762010,
    "sha256": "0f1ed4b23086ec77e78601feb17db80afd84d35721ad61f803bdd76d32f3a74c",
    "git_blob": "c3b83a7a598fb2573fd1fcd5a3803368df2e22a9"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_one_five_two_ten_future.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewOneFiveTwoTenFuture;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
