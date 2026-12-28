import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const base=process.argv[2]||".",own=n=>readFileSync(base+"/"+n,"utf8");
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D);
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),need=(p,m)=>{if(!p)throw Error(m);};
const I=JSON.parse(own("INPUTS.json")),manifest=JSON.parse(own("FILES.json")),files={};
for(const[n,p]of Object.entries(manifest.files)){files[n]=own(n);need(equal(H(files[n]),p),"whole owned file "+n);}
const B={};
for(const key of ["sources/NongrowingReturnObstructions.lean.txt","sources/ImportedAudit.lean.txt"]){const r=I.references[key];B[key]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});need(equal(H(B[key]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}),"whole source/audit "+key);}
const C=JSON.parse(own("CHECKS.json")),R=JSON.parse(own("COMBINED_REVIEW.json"));
const reportCheck=Function(own("check_report.js")+";return checkTask19Report;")();
const RC=reportCheck(R,C,I,H);need(RC.checks_failed===0&&equal(RC,JSON.parse(own("REPORT_CONTRACT_CHECKS.json"))),"current report contract");
const admissionCheck=Function(own("admission-format/check_admission.js")+";return checkAdmissionFormat;")();
const DC=admissionCheck(files,I,B,H);need(DC.checks_failed===0&&equal(DC,JSON.parse(own("admission-format/CHECKS.json"))),"exact admission delta");
console.log(JSON.stringify({status:"PASS",source_commit:I.core,preserved_mathematical_checks:C.checks_passed,current_report_contract_checks:RC.checks_passed,current_admission_delta_checks:DC.checks_passed,checks_failed:0,mathematical_checker_executions:0,native_processes:0,source_and_audit_edits:0}));
