import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 790823,
    "sha256": "1decfb1229e8df4ccdfd1c54c93cd93bf7ccc8dd85e96ceea808fc2d9f26987b",
    "git_blob": "68cd72222f61686695e9b8a0970c2da8dfcff4f8",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 37012,
    "sha256": "e0cafafcc46d75116039d2ebdef8c6d6faa24cc89d7fd76ae960f43821366bd1",
    "git_blob": "d292662b754caa8f30bb2fcabc7229a97f5fc085",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 128256,
    "sha256": "206f9e6b15da6d6c5d76c7105d3ddcd902e4dfbc3351be7274a2a9a08e17708c",
    "git_blob": "d55de35d21046665ea81c23590ee05f15c1e0b75",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_one_three_consumers.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenOneThreeConsumers;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
