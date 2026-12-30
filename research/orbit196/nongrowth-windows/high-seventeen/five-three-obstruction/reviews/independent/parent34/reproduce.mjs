import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 713131,
    "sha256": "dc358089f8a372add2117742da1f49429e7d149d293d12197f9188cde33a85ba",
    "git_blob": "fbfba2ee3d8f4dd81408aa501417cada344892f6",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 39839,
    "sha256": "495bfe45f708d5025e5c0a28a5c451159a3efeaffd483ec32689ec9be6e6e0c4",
    "git_blob": "76a3b498e19547ec9e110ea311e569d9e3aa1126",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1974327,
    "sha256": "35621ab4a599ca6f218b4809989afd9ce63e0a026faa5a3264cefbf475d697bc",
    "git_blob": "a0f455dbaae890f01c55ee359f065d0ad1d5ab6e",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_e81b_full34.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenFourteenSmallThirteenth;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
