import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 107102,
    "sha256": "8721f9fbcfdca0ee29695a3f564944f0ab6d6a85bd5e35ae0b2155ce25bff149",
    "git_blob": "681009bac48e878332fecc8b1da7f3820b3663cd"
  },
  "checker": {
    "bytes": 29927,
    "sha256": "0b9695eafe9d13509cfe6dd3083691fce48720d1fa1c76971743df8cce14914e",
    "git_blob": "3be0717acbf3a80116dd25bc8a71eede89a73bb8"
  },
  "report": {
    "bytes": 1000326,
    "sha256": "61b17163692290347350bf5072e2d8af5f9d3e16101ea874328ba2243c8cde90",
    "git_blob": "7b6dabcf2bc7c0e9e9e3a5c0d65578482eb00b68"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_ten63_bits_simp.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewTen63BitsAndSimp;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
