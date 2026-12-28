import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const root=process.argv[2]||".",read=n=>readFileSync(root+"/"+n,"utf8");
const I=JSON.parse(read("INPUTS.json")),R=JSON.parse(read("COMBINED_REVIEW.json"));
const H=Function(read("hash_runtime.js")+"\nreturn hashText;")();
const B=Object.fromEntries(Object.entries(I.references).map(([k,r])=>[k,execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:32*1024*1024})]));
const result=Function(read("check_admission.js")+"\nreturn checkAdmission;")()(I,B,R,H);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("CHECKS.json")))||result.checks_failed)throw Error("Admission completion mismatch");
console.log(JSON.stringify({schema:"p196-r134-returned-admission-completion-v1",source_core:I.source_core,current_documentary_checks:result.checks_passed,checks_failed:0,old_mathematical_checks_attributed:212,old_report_checks_attributed:55,old_suites_replayed:0,ordinary_reference_count:4,native_processes:0,original_requests:0}));
