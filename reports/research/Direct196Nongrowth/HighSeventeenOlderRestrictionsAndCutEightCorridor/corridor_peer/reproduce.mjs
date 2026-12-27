import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 369739,
    "sha256": "130ebe1bfe8154667ac6d6531b519ed2f2e317ce45b30a207db89075d1ff62c1",
    "git_blob": "0cba6927d1790e8b2711e2b868e939469f758e1f",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 45908,
    "sha256": "8ccb1f4ff54329933635faf259442b3d85f1ab5d7fd495d15f448c594ac7b43f",
    "git_blob": "4a95b861e54f7da06e0aaab78faca75d669e46a4",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 436543,
    "sha256": "9319e13ceadc44510632261d0e3fbae9f97932dda3c7225728b642a00211155e",
    "git_blob": "3ea13d3178203ca36490f35949e30e31a1df0df0",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_small_following_nine_corridor.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewSmallFollowingNineCorridor;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
