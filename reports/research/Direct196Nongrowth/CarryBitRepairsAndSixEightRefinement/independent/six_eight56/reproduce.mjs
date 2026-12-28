import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 392031,
    "sha256": "7a0570db9b5b8c1acb972cc335efe0ae51da107e3b46436124f44bc7e9f0d9c9",
    "git_blob": "5310be5c2796a8ad67906cf733607142808fdf73"
  },
  "checker": {
    "bytes": 49722,
    "sha256": "efaa5565840197ee4f5f0262aec8b1a459213e7aa4d08a48848e1bb00e546d2f",
    "git_blob": "9f4293b5f258f8f7cbfcc3f055d8922d5d0ae955"
  },
  "report": {
    "bytes": 8385969,
    "sha256": "1dc16be7e935c0aa6ddb2f5753257562e89713240ae545e9354b1fa609c13357",
    "git_blob": "96813eded7a20c89ad58e3c5e61860bfbb18b846"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_six_eight_refinement.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewSixEightRefinement;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
