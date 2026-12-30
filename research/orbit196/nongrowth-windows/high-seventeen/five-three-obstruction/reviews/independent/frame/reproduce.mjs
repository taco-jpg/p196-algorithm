import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 726548,
    "sha256": "b8ceac08e782682f36238a73334cacb691132c9f1cdb7ed63734666c5a820f8b",
    "git_blob": "3faf0030f7f5f4e5145be7f225b27da087bd5e0d",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 23712,
    "sha256": "2ff85096ce89d48e28c9fd8164c264b4e172288ea1ade18420e806f1ba812adb",
    "git_blob": "2de17a196b837b9247ce9be28b1796d18543efaa",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 76662,
    "sha256": "40a6836ceaba7cd20e6fad4f78e8cadcd94ab29b4a4b9f3d3c8f8ca9c336636f",
    "git_blob": "7bb93045cbd3408b46d6b2e683fe3354965adf23",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_frame7.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenFrame7;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
