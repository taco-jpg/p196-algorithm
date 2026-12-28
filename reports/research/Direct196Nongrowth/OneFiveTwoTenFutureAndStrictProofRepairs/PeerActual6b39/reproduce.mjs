import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 1896707,
    "sha256": "b20483fb2ebaf2a0894cf6afd8d239ae256855ceb27f0748f1cda7c516ecc57f",
    "git_blob": "438661ec02fedb0eddd4c68863f1a98ddd442d0f"
  },
  "checker": {
    "bytes": 43938,
    "sha256": "cbaebc377e90f781bcd788528ef7638e71a27d75c3751d0fc666b8ee49ce4e53",
    "git_blob": "8ac996c9c7c93fb39dae96594bdaf1012f3b4dcb"
  },
  "report": {
    "bytes": 386413,
    "sha256": "c928cf6c1416efc810c09d625d428273db8ae120a5e0c31e6bd2a0d51fef195e",
    "git_blob": "b50d380bc3fe2f1fd14c45b744197e1b2b7176cf"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_no_twelve_actual24.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewNineArmNoTwelveActual24;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
