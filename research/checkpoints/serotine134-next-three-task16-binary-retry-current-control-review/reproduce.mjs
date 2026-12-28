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
const C=Function(own("check_review.js")+";return checkRetry16Control;")()(I,B,H);
if(JSON.stringify(C)!==JSON.stringify(E)||C.checks_failed)throw Error("current review differs");
const R=JSON.parse(own("CONTROL_REVIEW.json")),Q=JSON.parse(own("REVIEWER_QUALIFICATION.json"));
const RC=Function(own("check_report.js")+";return checkRetry16Report;")()(I,B,R,C,H,Q);
if(JSON.stringify(RC)!==JSON.stringify(JSON.parse(own("REPORT_CONTRACT_CHECKS.json")))||RC.checks_failed)throw Error("report contract differs");
console.log(JSON.stringify({checks_passed:C.checks_passed,checks_failed:C.checks_failed,report_contract_checks:RC.checks_passed,report_contract_failed:RC.checks_failed,ordinary_references:Object.keys(B).length,ordinary_bytes:Object.values(I.references).reduce((n,r)=>n+r.bytes,0),metadata_snapshots:Object.keys(I.metadata).length,source_core:I.reviewed_commit,source_binding:I.binding_commit,author_final:I.author_final,roles:64,input_pins:61,modules:3,endpoints:7,stages:9,providers:122,cache:[452,91,44],native_acceptance:false,original196_status:"UNDECIDED"}));
