import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 489499,
    "sha256": "299579778a57c5f560f9cab9aceec6fcbe12eef733f37406c46f21ef7cb76344",
    "git_blob": "fc54ee543c575f42aee47b1441ddcb145b231931",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 50687,
    "sha256": "d92f39b4bccc6b180bd21c16a1ba090a239f0d3eb60fc151a14d9f8ad10b72d0",
    "git_blob": "082d19021eac0c668eab2ed9096bd04168246157",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 225689,
    "sha256": "d4f5345504dd22ea6c8c92c7800adaf45b64b2d18f8a7645bb2680ab5c86bf7d",
    "git_blob": "bc8a8bbc8009bff413c72b8ab09a5f55ce9cc451",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_zero_pair.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenZeroPair;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,counts:r.counts,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
