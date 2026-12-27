import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 320599,
    "sha256": "8232518e3fc953da64b86fc367fceaf8d8be9c997253f1fc068fdad119bd9b8a",
    "git_blob": "26e94db0799c4007b1b270cc6fbf3f66fec4b30c",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 36647,
    "sha256": "e0c675ce4f627152e0f238701527ccb76e1b7eeec52146575db1137c59007264",
    "git_blob": "9861729746e66bf5599bd588b1f51c3336ecfe08",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 283393,
    "sha256": "5e334fd05fa9c38fce4a55323d297ad2b166176c3305448faecbfe0b4129fa93",
    "git_blob": "9ad8227909d7ea2e0a6ff5b57c72ca506425efdb",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_ninth_eight_obstruction.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewNinthEightObstruction;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
