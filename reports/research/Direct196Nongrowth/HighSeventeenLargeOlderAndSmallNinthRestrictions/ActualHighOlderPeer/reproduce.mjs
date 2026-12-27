import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 1637654,
    "sha256": "5abfa238986deba235f343e19ab26e26376c83069e425478e14dd725f3a60f45",
    "git_blob": "9af62d8b55a6a9e51b4ef659f51a1f58fd7a7bae",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 46309,
    "sha256": "0db3c42760a0ac900f4a18575f8acc8d2b58f794221d824f6de27877d35ef567",
    "git_blob": "035021be76a494ec414123dc4b665cb8f8c63db6",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 933488,
    "sha256": "d874c083c3ba23124aaf5f6f7f80de491eb055feb1546ea6f4bae9321df61884",
    "git_blob": "482b56093515d5323ca4ae2de87008a55a45edc5",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_actual_high_older_deltas.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewActualHighOlderDeltas;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
