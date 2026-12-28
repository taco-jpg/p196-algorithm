import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 258261,
    "sha256": "b2c31ff61a532438a9a4235d01bdf16460a4bf5dc2cd6bf7ea71785baf3e9e31",
    "git_blob": "e81dac4ccfbb55ae675459b274f0eeb9d1144e9f"
  },
  "checker": {
    "bytes": 32624,
    "sha256": "d827dfa8f05907855535de462afc2c4489ad75a13ca72ffa1518690f37867772",
    "git_blob": "818db16fe4f27bd117a36c926f401b1b90a8d590"
  },
  "report": {
    "bytes": 593982,
    "sha256": "7ec77c6a46addf8513efac61e0c94cfde5f170a3633eb873ce27ea01148a6c8e",
    "git_blob": "af7ccd35563b9d0beaab4df884ecbd7533b8ac6f"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_next_ports.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewOneFiveTwoNextPorts;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
