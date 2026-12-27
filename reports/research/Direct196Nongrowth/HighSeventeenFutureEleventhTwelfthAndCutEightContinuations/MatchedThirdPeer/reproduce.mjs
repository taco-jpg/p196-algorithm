import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 351626,
    "sha256": "582e496b317330e93e98ada398fab9e2e0b48e7e2ecbd1dac047b512cbb81ce8",
    "git_blob": "812a24875cc9486001021c0d50eac41da83d07cc",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 45270,
    "sha256": "b399d95a6c17a1030ee100efe660add61b37f4eed52528f20b5896a27d0c6528",
    "git_blob": "d999de7105db8c9f307660778f6903c658f21c9f",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 264803,
    "sha256": "244ce51f2f10154b6e723b4a94f1573592cf7ae486041135dbf29ff3e2997df4",
    "git_blob": "7bd5c7e279fa0fe348e16e598f5e69dedbcdd031",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_matched_third_column.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenMatchedThirdColumn;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
