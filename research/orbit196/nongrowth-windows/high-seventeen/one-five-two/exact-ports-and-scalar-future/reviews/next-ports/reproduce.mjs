import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 964204,
    "sha256": "f83b3517a5754bc30f3b5c0cb17f2289794dcb3b45101a7909436f96fdf3f8bf",
    "git_blob": "8cf5b1342dfd319712d042977d3bf1c82532f5a9"
  },
  "checker": {
    "bytes": 39622,
    "sha256": "9a13ce38fd58581c732bc507e3ab69043f107f75d13f93774141867f0dbadb62",
    "git_blob": "ab63c6038620ca6a946acf000664080da3d55210"
  },
  "report": {
    "bytes": 6640063,
    "sha256": "cdd997dd627b4121eed7cc58872a76b62c3ae147cbd1c36e344a1bfe6de4aba7",
    "git_blob": "abb9a6d7bef0e1c18b2cc42e461185b5e0a7158c"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_next_ports_repair.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewNextPortsProofRepair;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
