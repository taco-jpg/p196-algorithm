import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 539276,
    "sha256": "7845c970311a9ae48f08ca947c5fbc8ffe20246ebc803709e64f07afa6d870bc",
    "git_blob": "f3996f78a4c94d529422e03a2c3d0ac54d00b022",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 46444,
    "sha256": "6f480c735d0bb209e92695c2ffcc678a68ec7ccc43812f116022dbbb942f6a82",
    "git_blob": "331974eacf19af06eda213d1034ba94cf2ae9224",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1913739,
    "sha256": "bb7cd09944bad808c854f35e3f5884b5f36ddbe15686f899767c92b44201453c",
    "git_blob": "f5a9aa111da97fdc64d77f76771d3a03aec6fadf",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_foundation48_proof_repair.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewFoundation48ProofRepair;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
