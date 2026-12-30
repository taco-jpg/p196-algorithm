import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 2785309,
    "sha256": "0f30cd0dd7edbe63dda727a0ead70bde8be16a05a32412425bfacd7ab8d589a2",
    "git_blob": "f28183ab9a0a1a25e0f00eb79f55668cca4df774"
  },
  "checker": {
    "bytes": 58638,
    "sha256": "212e18ce36138d5e2b81fbc133e4b545c3e164b91460555a0ad43bb94d096ce2",
    "git_blob": "296e29a8b8eb8274f431d9b780bd4b86ecfe5c2e"
  },
  "report": {
    "bytes": 494813,
    "sha256": "6e0ca41dda90d281bffa7215f5a161406663d8b402fe5b4803dd8d8156009f59",
    "git_blob": "3cfa6f719fa4a768ad39d49cf07543b389a4e3c0"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_actual_one_five_two.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewOneFiveTwoActual24;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
