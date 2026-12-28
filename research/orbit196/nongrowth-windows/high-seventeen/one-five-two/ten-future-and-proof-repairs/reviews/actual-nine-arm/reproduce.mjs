import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 2751740,
    "sha256": "6ce6598a643ca6eb9ff03dbb10f055d18f1eef26ab742fda245a6c351efabf34",
    "git_blob": "2cd0c3a455359ca961b902542a75d8d4a61fb4bb"
  },
  "checker": {
    "bytes": 45992,
    "sha256": "13d29cba745ef0696c148780108f4d84ac86314fe258bfa74282adfa2f6c35c4",
    "git_blob": "bb054d0c117f6a477dd6a1f2ed8c96b24d0cdaa8"
  },
  "report": {
    "bytes": 406104,
    "sha256": "62e5383396e6a828801bb211ab23ed6f82e3e55073213a0bff42f4829ef141f0",
    "git_blob": "b9ac8d2ef18c238c838a28f39bd93a14771623fd"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_nine_arm_small_fifteenth_actual24.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewNineArmSmallFifteenthActual24;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
