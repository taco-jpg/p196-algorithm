import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 641839,
    "sha256": "d74c42157b09195c17aac271ed896bfbbf1f4fe242fcccd42059af98f8c2587b",
    "git_blob": "70db54354b186c74d766c8aa38ca9172a8f7ba6a",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 37876,
    "sha256": "524b649af4ac9a18c9a89f62c286d1c406d5a60dc237f4656d0f4999e4cc3ad7",
    "git_blob": "f2c4b113d20504fd4a09c1a092c691e979964bb7",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 394816,
    "sha256": "eee986a55385cbe4d1160c74249143bc42549549b9979639ec965f1fdcb37f27",
    "git_blob": "46c11c5e204a8bdb643155ea93eb6f6626d5be05",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_older_matched_profiles.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewOlderMatchedProfiles;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
