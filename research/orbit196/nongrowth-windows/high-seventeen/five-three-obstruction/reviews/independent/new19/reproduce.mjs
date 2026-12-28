import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 263208,
    "sha256": "033fecb125cb8254c44d5805ff0a061605c91b1e99ee7478078bea4960956f8e",
    "git_blob": "37c5f73b9df661a1fa478dc3100f4288bbfd13d2",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 34514,
    "sha256": "831f8a3ba6532f5995d7d265f63fea24db987ba17cbda9b37ce1cf1428ec3240",
    "git_blob": "3e0ceddbf9cb2fc379a2371d824188d6eed9ec0a",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 100660,
    "sha256": "5b48c2faeb5de676b6499dce6fe8c5fbc69ace6b496487e63eb95f6bfa5f8170",
    "git_blob": "6ed617be48dc51cde77e7ef79b73456aad6d3bdb",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_point19.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewThreeNongrowingHighZeroZeroPoint19;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
