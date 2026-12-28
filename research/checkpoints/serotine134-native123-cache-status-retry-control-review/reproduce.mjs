import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const directory=process.argv[2]||".",own=n=>readFileSync(directory+"/"+n,"utf8");
const I=JSON.parse(own("INPUTS.json")),E=JSON.parse(own("CHECKS.json"));
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const rawHash=Function("D",own("hash_text.js")+";return hashText;")(D),memo=new Map();
const H=s=>{if(!memo.has(s))memo.set(s,rawHash(s));return memo.get(s);};
const B={};for(const[n,r]of Object.entries(I.reference_records)){
 const s=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});
 const p=H(s);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("ordinary reference "+n);B[n]=s;
}
const checker=own("check_review.js"),C=Function(checker+";return reviewCacheStatusRetry;")()(B,I,H);
if(JSON.stringify(C)!==JSON.stringify(E)||C.checks_failed)throw Error("independent current checks differ");
const R=JSON.parse(own("CONTROL_REVIEW.json")),Q=JSON.parse(own("REVIEWER_QUALIFICATION.json")),corrections=JSON.parse(own("CORRECTIONS.json")),ledger=JSON.parse(own("INTERFACE_LEDGER.json")),notes=own("CONTROL_FINDINGS.md");
const RC=Function(own("check_report.js")+";return checkCacheStatusRetryReport;")()(I,B,R,C,H,Q,checker,notes,corrections,ledger);
if(JSON.stringify(RC)!==JSON.stringify(JSON.parse(own("REPORT_CONTRACT_CHECKS.json")))||RC.checks_failed)throw Error("report contract differs");
console.log(JSON.stringify({checks_passed:C.checks_passed,checks_failed:C.checks_failed,groups:C.groups,report_contract_checks:RC.checks_passed,report_contract_failed:RC.checks_failed,whole_references:Object.keys(I.reference_records).length,whole_metadata:Object.keys(I.metadata).length,source_commit:I.core,bound_commit:I.bound,modules:2,endpoints:5,stages:6,providers:123,static_actual_edges:84,declared_dynamic_edges:12,native_acceptance:false,original196_status:"UNDECIDED"}));
