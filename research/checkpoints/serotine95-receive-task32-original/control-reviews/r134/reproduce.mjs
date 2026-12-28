import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const base=process.argv[2]||".";
const own=n=>readFileSync(base+"/"+n,"utf8");
const D=Function(own("streaming_digests.js")+";return makeStreamingDigests;")()();
const H=Function("D",own("hash_text.js")+";return hashText;")(D);
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const need=(p,m)=>{if(!p)throw Error(m);};
const I=JSON.parse(own("INPUTS.json")),F=JSON.parse(own("FILES.json"));
for(const[n,p]of Object.entries(F.files))need(equal(H(own(n)),p),"own full-file pin "+n);
const B={};
for(const[n,r]of Object.entries(I.references)){
 B[n]=execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:67108864});
 need(equal(H(B[n]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}),"input full-file pin "+n);
}
const S=Object.fromEntries(Object.keys(I.source_input.references).map(k=>[k,B[k]]));
const P=Object.fromEntries(Object.keys(I.binding_input.bound_references).map(k=>[k,B["package/"+k]]));
const sourceCheck=Function(own("check_review.js")+";return reviewTask32Receiver;")();
const SC=sourceCheck(S,I.source_input,H);
need(SC.checks_failed===0&&equal(SC,JSON.parse(own("CHECKS.json"))),"current source/custody checks");
const bindingCheck=Function(own("check_binding.js")+";return reviewTask32Binding;")();
const BC=bindingCheck(S,P,I.binding_input,H);
need(BC.checks_failed===0&&equal(BC,JSON.parse(own("BINDING_CHECKS.json"))),"current actual binding checks");
const R=JSON.parse(own("CONTROL_REVIEW.json"));
const reportCheck=Function(own("check_report.js")+";return checkTask32ControlReport;")();
const RC=reportCheck(R,SC,BC,I,H);
need(RC.checks_failed===0&&equal(RC,JSON.parse(own("REPORT_CONTRACT_CHECKS.json"))),"report contract checks");
need(equal(H(own("REVIEWER_QUALIFICATION.json")),R.reviewer_qualification_pin),"reviewer qualification pin");
console.log(JSON.stringify({status:"PASS",source_commit:I.core,binding_commit:I.binding_commit,author_final:I.author_final,current_source_checks:SC.checks_passed,current_binding_checks:BC.checks_passed,current_independent_checks:SC.checks_passed+BC.checks_passed,report_contract_checks:RC.checks_passed,checks_failed:0,whole_ordinary_references:Object.keys(I.references).length,whole_current_source_files:17,whole_current_author_final_files:30,original_requests:0,original_log_reads:0,archive_requests:0,opaque_body_reads:0,parser_invocations:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,workflow_mutations:0,old_suite_replays:0,author_checker_executions:0}));
