import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "code": {
    "bytes": 8465,
    "sha256": "b0d5eb751474c153142ca60c874e7a4319ba0b49069d33c2bf2d692fe6a87839",
    "git_blob": "a6921a5a77979d9d20170a539ce94f1c4f0e6b74",
    "created": true,
    "full_readback": true,
    "executed": false,
    "history": "Creation returned the exact expected Git SHA; the subsequent full-readback comparison failed before its response was preserved."
  },
  "input": {
    "bytes": 431627,
    "sha256": "10cadcd2275970074f293704cd216377d8fb93c219bf1d40d6473c68336b5619",
    "git_blob": "b9a3f0bdecd4a77cb5d15a68de6edee315fd023f",
    "created": true,
    "full_readback": true
  },
  "report": {
    "bytes": 9986,
    "sha256": "ce6b56f88c085bce342dadb1588fd3191c28efd078f193ad92cb37687068e9a0",
    "git_blob": "5e57b89d21eaa53741a15c44efc45f5c3e044159",
    "created": true,
    "full_readback": true
  }
};
function pin(s){const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function verify(label,s,p){const q=pin(s);for(const k of["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(label+" "+k+" mismatch");}
const [inputPath,codePath,reportPath]=process.argv.slice(2);
if(!reportPath)throw Error("Usage: node reproduce.mjs AUTHOR_INPUTS.json build_source.js AUTHOR_REPORT.json");
const ir=fs.readFileSync(inputPath,"utf8"),code=fs.readFileSync(codePath,"utf8"),rr=fs.readFileSync(reportPath,"utf8");
verify("inputs",ir,expected.input);verify("builder",code,expected.code);verify("report",rr,expected.report);
const run=()=>new Function(code+";return run;")()(JSON.parse(ir));
const a=run(),b=run();
if(JSON.stringify(a)!==JSON.stringify(b)||JSON.stringify(a.report,null,2)+"\n"!==rr)throw Error("Whole output/report mismatch");
for(const [name,s]of Object.entries(a.files))verify(name,s,a.report.files[name]);
process.stdout.write(JSON.stringify({status:a.report.status,checks:a.report.checks_passed,findings:a.report.findings_count,all_outputs_exact:true,report:pin(rr)},null,2)+"\n");
