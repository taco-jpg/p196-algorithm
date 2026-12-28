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
for(const[n,r]of Object.entries(I.metadata_evidence)){
 const p=H(r.body);if(p.bytes!==r.pin.bytes||p.sha256!==r.pin.sha256||p.git_blob!==r.pin.git_blob)throw Error("metadata "+n);
 if(JSON.stringify(JSON.parse(r.body))!==JSON.stringify(I.metadata[n]))throw Error("metadata parse "+n);
}
const C=Function(own("check_review.js")+";return checkTask41Repair;")()(I,B,H);
if(JSON.stringify(C)!==JSON.stringify(E)||C.checks_failed)throw Error("current review differs");
const R=JSON.parse(own("COMBINED_REVIEW.json")),Q=JSON.parse(own("REVIEWER_QUALIFICATION.json"));
const RC=Function(own("check_report.js")+";return checkTask41RepairReport;")()(I,B,R,C,H,Q);
if(JSON.stringify(RC)!==JSON.stringify(JSON.parse(own("REPORT_CONTRACT_CHECKS.json")))||RC.checks_failed)throw Error("report contract differs");
if(JSON.stringify(H(own("MATHEMATICAL_REVIEW.md")))!==JSON.stringify(R.mathematical_review_pin))throw Error("mathematical review pin");
console.log(JSON.stringify({checks_passed:C.checks_passed,checks_failed:C.checks_failed,report_contract_checks:RC.checks_passed,report_contract_failed:RC.checks_failed,whole_references:Object.keys(B).length,whole_reference_bytes:Object.values(I.references).reduce((n,r)=>n+r.bytes,0),metadata_records:Object.keys(I.metadata_evidence).length,full_types:2,raw_type_bytes:C.raw_type_bytes,callers:C.callers,findings:8,source_commit:I.reviewed_commit,native_acceptance:false,original196_status:"UNDECIDED"}));
