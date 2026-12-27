import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 544495,
    "sha256": "153ae04fca5cd5146972ffd41fdd56b3429cc114e3355e16a3e133fffafa19d7",
    "git_blob": "b700ba50301d8e7371c7242b3d526203af910b8e",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 56825,
    "sha256": "75d1b555dcc270cbd198ad451e30a9dbacd31285df00757de07e5335304ebc3d",
    "git_blob": "e32047330daa832b206b854f92e82d16d1de0f1d",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1003947,
    "sha256": "90bccf4933642484ab8561b4cc629f9e75e21ae21d8281fa9f4f7132ba13c444",
    "git_blob": "9a9fdeb5f56357c715a6a49d0ce8b4aba5543d9f",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_cut_seven_frames_bounds.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewCutSevenFramesAndBounds;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
