import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const directory=process.argv[2]||".",own=n=>readFileSync(directory+"/"+n,"utf8");
const I=JSON.parse(own("INPUTS.json")),E=JSON.parse(own("CHECKS.json"));
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D),B={};
for(const[n,r]of Object.entries(I.references)){
 B[n]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});
 const p=H(B[n]);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("input "+n);
}
const C=Function(own("check_control.js")+";return checkTask16Receiver;")()(I,B,H);
if(JSON.stringify(C)!==JSON.stringify(E)||C.checks_failed)throw Error("current review differs");
const R=JSON.parse(own("CONTROL_REVIEW.json")),Q=JSON.parse(own("REVIEWER_QUALIFICATION.json"));
const RC=Function(own("check_report.js")+";return checkTask16ReceiverReport;")()(I,B,R,C,H,Q);
if(JSON.stringify(RC)!==JSON.stringify(JSON.parse(own("REPORT_CONTRACT_CHECKS.json")))||RC.checks_failed)throw Error("report contract differs");
if(JSON.stringify(H(own("FINDINGS.md")))!==JSON.stringify(R.findings_document_pin))throw Error("findings pin");
console.log(JSON.stringify({checks_passed:C.checks_passed,checks_failed:C.checks_failed,report_contract_checks:RC.checks_passed,report_contract_failed:RC.checks_failed,whole_references:Object.keys(B).length,whole_reference_bytes:Object.values(I.references).reduce((n,r)=>n+r.bytes,0),selected_modules:1,full_endpoints:2,members:10,original_receipts:3,old_providers:122,source_commit:I.source_commit,receiver_executed:false,original_requests:0,native_processes:0,original196_status:"UNDECIDED"}));
