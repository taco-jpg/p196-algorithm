import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "code": {
    "bytes": 12544,
    "sha256": "b3bc52b423a8a7a87627ad7f56927759287b437023d39f62cf0d12687774c755",
    "git_blob": "71dccb3de51e7b2a48796d6134d7e053252bcbcf"
  },
  "input": {
    "bytes": 277442,
    "sha256": "9d6a5b007568b6595ea3460d6212a5c9f8f80cca25c7f1660bf9f0246ea73b0c",
    "git_blob": "1659e4c6a6c0c302d251ae3d8eaab6899e478845"
  },
  "report": {
    "bytes": 38390,
    "sha256": "0802132c967733cbedb4c27bcf520ba61f28ed0d938ad79794d721fbada61965",
    "git_blob": "737fbce83e772eea7d041550d0e73053c2309a3f"
  }
};
function pin(s){const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function verify(label,s,p){const q=pin(s);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(label+" "+k+" mismatch");}
const [ip,cp,rp]=process.argv.slice(2);
if(!rp)throw Error("Usage: node reproduce.mjs INPUTS.json independent_review.js REPORT.json");
const ir=fs.readFileSync(ip,"utf8"),code=fs.readFileSync(cp,"utf8"),rr=fs.readFileSync(rp,"utf8");
verify("input",ir,expected.input);verify("checker",code,expected.code);verify("report",rr,expected.report);
const run=()=>JSON.stringify(new Function("input",code)(JSON.parse(ir)),null,2)+"\n";
const a=run(),b=run();
if(a!==b||a!==rr)throw Error("Whole-report replay mismatch");
const r=JSON.parse(a);
process.stdout.write(JSON.stringify({status:r.status,checks:r.checks,findings:r.findings_count,two_whole_reports_exact:true,report:pin(a)},null,2)+"\n");
