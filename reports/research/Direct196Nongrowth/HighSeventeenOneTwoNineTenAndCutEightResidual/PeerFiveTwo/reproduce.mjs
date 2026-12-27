import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 1507016,
    "sha256": "ec1df2ebad6211988fbc56de911adbd63a7fa2b2e1c70e01d1e437f341d9335c",
    "git_blob": "941f653b817957f5c006352f092ccf14997dcc5f"
  },
  "checker": {
    "bytes": 45477,
    "sha256": "74dca811639ed6b4f9baee490248686020003849200eff04390dd5e8eb8ebebb",
    "git_blob": "13842e59d8e8689972d7072d03042b2e45d4037c"
  },
  "report": {
    "bytes": 319968,
    "sha256": "d3d6194cc267d201ac394e2316783b7e31b54d7c37143072d93eba8b435360b5",
    "git_blob": "418ed5e767b1597d545f0a9a0fd0ab900101b82c"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_one_five_two_small.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewOneFiveTwoSmall;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
