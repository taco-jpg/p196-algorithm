import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 292327,
    "sha256": "e39825d25aa41c6c3aeecdd98fa653e638d2db4b55d7244dd4c5c6f635b0d9c7",
    "git_blob": "8a5ec1237e54cb4e5e306ad6d8a7296bfd39efb9"
  },
  "checker": {
    "bytes": 36785,
    "sha256": "02dee0736ad9af53ac3e8522a820815c28c9298e695982d1270bdee8af37248d",
    "git_blob": "08be440986ad53840f271a49987c9087d1aa665a"
  },
  "report": {
    "bytes": 1196496,
    "sha256": "880a93fdcb477957d04ba3ae310eac78ed3e54c06a7fdc86a1bf85f03a9de3ca",
    "git_blob": "51ea013cbe2579b13abe46279161743210fbd4b6"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_one_two_nine_ten_full22.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewOneTwoNineTenFull22;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
