import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 851551,
    "sha256": "b7c7b8ea33b7b29eba6d55f2153061d70a5658043f43c0002034662e30136282",
    "git_blob": "7396daeab9207b570f7beda5eece3fcd9b7dbb5b",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 51906,
    "sha256": "99e0aa8ca9a4d44d77429b806e8883040d64c0c96cac36740bf52ea152d2fb2c",
    "git_blob": "8deaee2b4aa9a10c92ec649cfa232a246b4a85e9",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 341920,
    "sha256": "d770009828257230f97a1e21f09d60c758b48592daa5ccc9735c5b5287855abc",
    "git_blob": "ec1bbd3e1d3ef5d9b02c6fc8fed53239f65fbe9e",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_double_zero.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenDoubleZero;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
