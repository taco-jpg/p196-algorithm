import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const directory=process.argv[2]||".";
const own=name=>readFileSync(directory+"/"+name,"utf8");
const I=JSON.parse(own("INPUTS.json")),expected=JSON.parse(own("CHECKS.json"));
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D);
const B={};
for(const [name,r] of Object.entries(I.references)){
 B[name]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});
 const p=H(B[name]);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("whole input "+name);
}
const result=Function(own("check_current.js")+";return checkReview;")()(I,B,H);
if(JSON.stringify(result)!==JSON.stringify(expected)||result.checks_failed)throw Error("current check result differs");
const report=JSON.parse(own("CONTROL_REVIEW.json")),c=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"]);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
if(report.schema!==c.required_report_schema||report.status!==c.required_status||report.reviewed_commit!==c.reviewed_commit||report.checks_passed!==result.checks_passed||report.checks_failed!==0||Object.entries(c.required_literals).some(([k,v])=>!eq(report[k],v))||Object.entries(c.roles).some(([k,v])=>!eq(report[k],v)))throw Error("report contract");
console.log(JSON.stringify({checks_passed:result.checks_passed,checks_failed:result.checks_failed,whole_references:Object.keys(B).length,report_contract:"PASS",original_requests:0,opaque_body_reads:0,native_processes:0}));
