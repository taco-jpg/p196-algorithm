import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 292591,
    "sha256": "4d81364afa5518f276122a6477e542609ec7f786224846e50e4a760a2c91b1c6",
    "git_blob": "dd7e7d2b3939fee767817844fa47721a5f5015e5",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 44545,
    "sha256": "d97fa9e6b576ef146843410359d56af9bb1325dfa2b12153d6fc4b9798925741",
    "git_blob": "506f906464f074af6e0d820f410ee75a460a2ab8",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 2425807,
    "sha256": "0bdc61c86ac313b99ed58167fe2f38933f82f32b108d0c731d79061399d0b49b",
    "git_blob": "0370c2573a4c0e2cde198b0b3764b287026eea19",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_one_four_five_fourteen_leaf.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewOneFourFiveFourteenLeaf;")();
const actual=JSON.stringify(review(JSON.parse(input)))+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
