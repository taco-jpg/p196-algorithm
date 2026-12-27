import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 447238,
    "sha256": "7448c72ec24e13c33ace5f228a6821ebf815902856b41206c808ce7d49413607",
    "git_blob": "9b0dee67439209863179cfad14c70696ff328719",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 47234,
    "sha256": "a436ddb621006eeb13adbcb3ee9e5443c517ef5cff5897ec2c781a5d1708cfdd",
    "git_blob": "43234db2f258922b8fd5d3eb30f448cad51176fb",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 184816,
    "sha256": "57e4ffe4321071d5693303404f59f3b464f4c4d283ea16bbb65160fbe1b0d209",
    "git_blob": "657e740bf2e2f64a688aadf50d230e409c261174",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_initial_growth_consumers.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenInitialGrowthConsumers;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
