import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 285477,
    "sha256": "24c0f605358c336a70fad4018e8648bedbb457c6a6078183a63cfa156e31aa2d",
    "git_blob": "9bee5083bc725c3ab185baa1bfe7026c47da2bb5"
  },
  "checker": {
    "bytes": 33256,
    "sha256": "d91fbdff12011facc1e4711c38fbe59c6cc3fdd381996a05889a2b6c4751c07a",
    "git_blob": "f40b37487c3fcd571ca1735354b40cc1d4abd34d"
  },
  "report": {
    "bytes": 77135,
    "sha256": "440d7f4d5c089bb94aa6a66223eb691cc2e135ecde3421723234907ab7839ffa",
    "git_blob": "d2e552bc4201aeb599ee0f18db4b7147cf63cdb3"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_full22_proof_repair.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewFull22ProofRepair;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
