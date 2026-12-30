import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 62317,
    "sha256": "f929bd0b11caf4d3bec1b82c7ed5d7ea2bf4e57d366787c29a1424301cd96c29",
    "git_blob": "679eae303915a1b986e410c4eee50bcbcadf867c"
  },
  "checker": {
    "bytes": 24669,
    "sha256": "7f305ab0175864f0b89d464b630e6ab83dbe9aaa1e30809b4711ce4b6cdafa2f",
    "git_blob": "763ee73b99d01a84eaa220bae5b2bf2ea3dc41f0"
  },
  "report": {
    "bytes": 419733,
    "sha256": "ec02dc7366fd67482bbd74f2b20577f892cd22cbebca54fcfae60281e3204c69",
    "git_blob": "6d2d50868c49d127d90cf01e59539d88d6ee14c2"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_growing22_bit_split.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewGrowing22BitSplit;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
