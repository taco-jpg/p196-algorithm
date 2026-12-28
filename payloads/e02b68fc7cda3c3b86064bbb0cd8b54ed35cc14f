import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 300299,
    "sha256": "dd2f15252221b352f4221f05ca8076afe9ce5a728b04db5ec5464b5830d1617e",
    "git_blob": "f8461900cf7a651864e85a548cd5926be86433dd",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 39674,
    "sha256": "c8d4e0367e84b2d039590ce92f00cc10fe6c8cf9073ff417f3540ca21def1bba",
    "git_blob": "d3dbfbe2fe2098406adb85a655b2892028068d48",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 130833,
    "sha256": "34363131284bb7e62b27588b64e6cb4e8a0fa1a3320d6c025a0ed261cdcf5d9f",
    "git_blob": "445fa2e3c49f7f2654949cbc857b323865d4d39a",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_third_future_ports.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenThirdFuturePorts;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
