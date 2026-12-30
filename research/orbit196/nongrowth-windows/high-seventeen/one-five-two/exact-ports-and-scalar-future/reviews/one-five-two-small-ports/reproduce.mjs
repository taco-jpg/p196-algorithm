import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 503230,
    "sha256": "332b78c34090a228080a182c311abc55f20398cbd950f0000cd92d24e14c2f57",
    "git_blob": "413c2be7ea02563e0f2f83bd9bd172781a471e5f"
  },
  "checker": {
    "bytes": 20968,
    "sha256": "bcaa4faaa66ba1fdebcc9d790e26ff5d7a09d4e909cefdd2e8be663a1c514a83",
    "git_blob": "c81ba0b9bd57a7f18de16dd197be99ad9c404888"
  },
  "report": {
    "bytes": 70030,
    "sha256": "09a7b7fc7a0c183a3fd07969af1f277974ed432fac34457784c61ca4f37f0a5d",
    "git_blob": "14a41032e671c3ac11d49508fd12f95badcf7a8f"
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_small30_ports_exposure.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewSmall30PortsExposure;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
