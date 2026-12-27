import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 278439,
    "sha256": "c1e3c0cca1591367d7b554ef02efa6e87686a09c98b6f993b245b76bbdbc2118",
    "git_blob": "4fe79303ccf00d5c15c224e65e24416beb3b92bf",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 31657,
    "sha256": "81721a01add18c0c3255fe7d960583f8e9fa6cbed9d159eaf64833ef735176b8",
    "git_blob": "3dcf4d3f863ff66aba240eba06a331efd02971f2",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 97796,
    "sha256": "75a631f1511f0970d28ea16a4b9678989ec57f4c78d76a0a990ec083a31cd552",
    "git_blob": "720ddfe4e290bbb61b7631663e6e5041c974739a",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_nine_return.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenNineReturn;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
