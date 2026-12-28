import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const base=process.argv[2]||".";
const own=n=>readFileSync(base+"/"+n,"utf8");
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D);
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const need=(p,m)=>{if(!p)throw Error(m);};
const I=JSON.parse(own("INPUTS.json"));
const F=JSON.parse(own("FILES.json"));
for(const[n,p]of Object.entries(F.files))need(equal(H(own(n)),p),"own full-file pin "+n);
const B={};
for(const[n,r]of Object.entries(I.references)){
 B[n]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});
 need(equal(H(B[n]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}),"input full-file pin "+n);
}
const check=Function(own("check_control.js")+";return reviewProjectClosure;")();
const C=check(B,I,H);need(C.checks_failed===0,"current review failure");
need(equal(C,JSON.parse(own("CHECKS.json"))),"saved current review mismatch");
const R=JSON.parse(own("CONTROL_REVIEW.json"));
const reportCheck=Function(own("check_report.js")+";return checkControlReport;")();
const RC=reportCheck(R,C,I,B,H,own("check_control.js"));need(RC.checks_failed===0,"report contract failure");
need(equal(RC,JSON.parse(own("REPORT_CONTRACT_CHECKS.json"))),"saved report checks mismatch");
console.log(JSON.stringify({status:"PASS",source_commit:I.core,current_checks:C.checks_passed,report_contract_checks:RC.checks_passed,checks_failed:0,complete_ordinary_refs:Object.keys(I.references).length,complete_metadata:Object.keys(I.metadata).length,old_suite_replays:0,native_processes:0}));
