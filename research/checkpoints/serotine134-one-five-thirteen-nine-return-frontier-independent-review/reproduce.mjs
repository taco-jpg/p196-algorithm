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
 const p=H(r.body);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("metadata "+n);
 if(JSON.stringify(JSON.parse(r.body))!==JSON.stringify(I.actual_metadata[n]))throw Error("metadata parse "+n);
}
const C=Function(own("check_review.js")+";return checkTask42CurrentReview;")()(I,B,H);
if(JSON.stringify(C)!==JSON.stringify(E)||C.checks_failed)throw Error("current review differs");
const R=JSON.parse(own("COMBINED_REVIEW.json")),Q=JSON.parse(own("REVIEWER_QUALIFICATION.json"));
const RC=Function(own("check_report.js")+";return checkTask42Report;")()(I,B,R,C,H,Q);
if(JSON.stringify(RC)!==JSON.stringify(JSON.parse(own("REPORT_CONTRACT_CHECKS.json")))||RC.checks_failed)throw Error("report contract differs");
if(JSON.stringify(H(own("MATHEMATICAL_REVIEW.md")))!==JSON.stringify(R.mathematical_review_pin))throw Error("mathematical review pin");
console.log(JSON.stringify({checks_passed:C.checks_passed,checks_failed:C.checks_failed,report_contract_checks:RC.checks_passed,report_contract_failed:RC.checks_failed,whole_references:Object.keys(B).length,whole_reference_bytes:Object.values(I.references).reduce((n,r)=>n+r.bytes,0),metadata_records:Object.keys(I.metadata_evidence).length,full_types:8,raw_type_bytes:C.raw_type_bytes,callers:C.caller_counts,findings:16,source_commit:I.reviewed_commit,task26_pending_compatibility_sites:[156,181],native_acceptance:false,original196_status:"UNDECIDED"}));
