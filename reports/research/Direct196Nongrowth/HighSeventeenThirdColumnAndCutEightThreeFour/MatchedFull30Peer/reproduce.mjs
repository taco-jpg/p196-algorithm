import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 336420,
    "sha256": "249d15fba06439f9857c47d097c7395854ad077a40a9ae97b5500e144152b429",
    "git_blob": "fd418a993b977eb7f698187b4dda8ba5d448df79",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 45857,
    "sha256": "41b59485a51ab91900c2fb29c521bdcf911c428133cc7efdb85aea8ad1521873",
    "git_blob": "673edd0192672af0802d59abe30873b21b805bf8",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 292101,
    "sha256": "ee4ae3ab427603b91e9226bd527329708520f1dd3ab67d6aa299fc9b9d8337e1",
    "git_blob": "f61cf1623c22d9d1f30d7a46dabd8c8fb67af7da",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_matched_two_column.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenMatchedTwoColumn;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
