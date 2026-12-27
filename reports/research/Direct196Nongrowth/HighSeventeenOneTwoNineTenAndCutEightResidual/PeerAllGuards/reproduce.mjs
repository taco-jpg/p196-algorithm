import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 233245,
    "sha256": "7e843f45cf4c3946554e0ff7c716a0630ecf0b6e6e392fe945ce16ec850286ed",
    "git_blob": "b17bc65c091b8993e0b1a74b3ae3b82cfa4e2d35"
  },
  "checker": {
    "bytes": 23574,
    "sha256": "8ed1b8054140fb39b16aae13657ca973008c0c8ab3970afc34c65aaf27d5a29d",
    "git_blob": "6f121edeb215f764fb98e63a3cefbc7823cd0651"
  },
  "report": {
    "bytes": 37538,
    "sha256": "30b4b8ca704ae395442b42d4322bbd4d6a94d8bf61ef571d521859ecf1f6714d",
    "git_blob": "5ae15a53eda9c24b9b55ed07c60a686c9fc81ffd"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_allguards_export.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenAllGuardsExport;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
