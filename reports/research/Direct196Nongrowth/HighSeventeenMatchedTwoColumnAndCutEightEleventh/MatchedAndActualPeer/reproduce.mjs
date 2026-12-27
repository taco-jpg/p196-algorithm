import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 2361416,
    "sha256": "465e54c70710e6689d1295f83dc5e0fd31e325e4aad66672e37d0150e23fd284",
    "git_blob": "214ffc68cc37774a6b5dd712f5ff1995bce8ac68",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 56789,
    "sha256": "f4bfa79fcebd123b1532d06424bc7c2535c0de9f360327baec2ef16321cd678f",
    "git_blob": "77e4665bfc80c0e6cbe0ed67ffa6b34f700f37f6",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 955260,
    "sha256": "e2b71063f1a7e253c578be03847ca3c824adb2545a5791a52e120cf0e2a0f647",
    "git_blob": "7c8989bf5ceb7f204aaed39ea12f9a3adf9efbd6",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_matched_seven_eighteen_actual.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewMatchedSevenEighteenActualDeltas;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
