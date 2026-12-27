import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 336074,
    "sha256": "77291e06910aa9d3e1e1984c9a5a0fae0764453aae4204867c41b72252166d5a",
    "git_blob": "fa86f90aab8cad2f3a397208c44af52d5476bdff",
    "created": true,
    "full_readback": true
  },
  "code": {
    "bytes": 7282,
    "sha256": "a216e8de7b8cb0de079ec36a934747ccec7b528caba139c413fb8d9e584f8ae5",
    "git_blob": "fc4b435f7a0672cac92d6bb99d88bfdcfaacfed7",
    "created": true,
    "full_readback": true
  },
  "report": {
    "bytes": 10242,
    "sha256": "990491efee737fa0f252d8a1976142760391c3b2b3424080f8975ed704fa3cc6",
    "git_blob": "113769c7c36d33dcbf67a7ee611e12e539bc3495"
  },
  "source": {
    "bytes": 16875,
    "sha256": "7838931ee219f1672069fbd5d290e859f41739d130cb144f1dfb4713f44546b2",
    "git_blob": "46a1837a5980f9c332273f89917066edb2f890bc",
    "created": true,
    "full_readback": true
  },
  "audit": {
    "bytes": 1238,
    "sha256": "feef725e0a71528f91f299650c5ba556332eec60aa2ea6056cdbf2e890d44884",
    "git_blob": "86557ab143e00eb95892b62f764195a201ca3905",
    "created": true,
    "full_readback": true
  }
};

const [ip,cp,rp]=process.argv.slice(2);if(!rp)throw Error("Usage: node reproduce.mjs INPUTS.json author_checks.js REPORT.json [outdir]");
const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
const verify=(n,s,p)=>{const q=pin(s);for(const k of["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(n+" "+k);};
const ir=fs.readFileSync(ip,"utf8"),code=fs.readFileSync(cp,"utf8"),rr=fs.readFileSync(rp,"utf8");
verify("input",ir,expected.input);verify("checker",code,expected.code);verify("report",rr,expected.report);
const run=()=>JSON.stringify(new Function("input",code)(JSON.parse(ir)),null,2)+"\n";
const a=run(),b=run();if(a!==b||a!==rr)throw Error("whole report mismatch");
const inp=JSON.parse(ir);verify("source",inp.source,expected.source);verify("audit",inp.audit,expected.audit);
const out=process.argv[5];if(out){fs.mkdirSync(out,{recursive:true});fs.writeFileSync(out+"/FourNinesSmallFifthForward.lean.txt",inp.source);fs.writeFileSync(out+"/ImportedAudit.lean.txt",inp.audit);}
const result=JSON.parse(a);process.stdout.write(JSON.stringify({status:result.status,checks:result.checks,findings:result.findings_count,two_reports_exact:true,report:pin(a)},null,2)+"\n");
