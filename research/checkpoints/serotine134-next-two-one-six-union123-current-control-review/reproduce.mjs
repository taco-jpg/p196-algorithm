import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
const directory=process.argv[2]||".",own=n=>readFileSync(directory+"/"+n,"utf8");
const I=JSON.parse(own("INPUTS.json")),E=JSON.parse(own("CHECKS.json"));
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D),raw={},B={};
const verify=(name,text,pin)=>{const p=H(text);if(p.bytes!==pin.bytes||p.sha256!==pin.sha256||p.git_blob!==pin.git_blob)throw Error("input "+name);};
for(const[n,r]of Object.entries(I.references)){raw[n]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});verify(n,raw[n],r);}
for(const[n,r]of Object.entries(I.metadata)){raw[n]=r.body;verify(n,raw[n],r);}
for(const[n,id]of Object.entries(I.aliases)){if(!(id in raw))throw Error("missing alias "+n);B[n]=raw[id];}
const checker=own("check_review.js"),C=Function(checker+";return reviewCurrentNative123;")()(I,B,H);
if(JSON.stringify(C)!==JSON.stringify(E)||C.checks_failed)throw Error("current review differs");
const R=JSON.parse(own("CONTROL_REVIEW.json")),Q=JSON.parse(own("REVIEWER_QUALIFICATION.json")),corrections=JSON.parse(own("CORRECTIONS.json")),notes=own("CONTROL_FINDINGS.md");
const RC=Function(own("check_report.js")+";return checkCurrentNative123Report;")()(I,B,R,C,H,Q,checker,notes,corrections);
if(JSON.stringify(RC)!==JSON.stringify(JSON.parse(own("REPORT_CONTRACT_CHECKS.json")))||RC.checks_failed)throw Error("report contract differs");
console.log(JSON.stringify({checks_passed:C.checks_passed,checks_failed:C.checks_failed,components:C.components,report_contract_checks:RC.checks_passed,report_contract_failed:RC.checks_failed,whole_references:Object.keys(I.references).length,whole_metadata:Object.keys(I.metadata).length,source_commit:I.core,modules:2,endpoints:5,stages:6,providers:123,native_acceptance:false,original196_status:"UNDECIDED"}));
