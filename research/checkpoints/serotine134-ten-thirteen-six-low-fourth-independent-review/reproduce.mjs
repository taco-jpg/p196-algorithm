import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const base=process.argv[2]||".";
const own=n=>readFileSync(base+"/"+n,"utf8");
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),need=(v,m)=>{if(!v)throw Error(m);};
const I=JSON.parse(own("INPUTS.json")),F=JSON.parse(own("FILES.json")),B={};
for(const[n,p]of Object.entries(F.files))need(eq(H(own(n)),p),"whole review file "+n);
for(const[k,r]of Object.entries(I.references)){B[k]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});need(eq(H(B[k]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}),"whole ordinary reference "+k);}
const C=Function(own("check_review.js")+";return checkLowFourth;")()(B,I,H);
need(C.checks_failed===0&&eq(C,JSON.parse(own("CHECKS.json"))),"current independent checks");
const R=JSON.parse(own("COMBINED_REVIEW.json")),Q=JSON.parse(own("REVIEWER_QUALIFICATION.json")),M=own("MATHEMATICAL_REVIEW.md");
const RC=Function(own("check_report.js")+";return checkLowFourthReport;")()(R,C,I,H,M,Q);
need(RC.checks_failed===0&&eq(RC,JSON.parse(own("REPORT_CONTRACT_CHECKS.json"))),"current report-contract checks");
console.log(JSON.stringify({status:"PASS",reviewed_commit:I.source_core,independent_source_checks:C.checks_passed,report_contract_checks:RC.checks_passed,checks_failed:0,ordinary_references:Object.keys(I.references).length,native_processes:0,author_checker_executions:0,retained_scalar_census_executions:0}));
