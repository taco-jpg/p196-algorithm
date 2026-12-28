"use strict";
function runReturnedTask21Review(files){
 const {H}=require("./hash_runtime.cjs"),{checkTask21CurrentWrappers}=require("./check_source.cjs"),{checkTask21Report}=require("./check_report.cjs"),I=JSON.parse(files["INPUTS.json"]),R=JSON.parse(files["COMBINED_REVIEW.json"]),bindings=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(name,pass)=>{bindings.push({name,pass:pass===true});if(!pass)throw Error(name);};
 ok("complete_input_pin",eq(H(files["INPUTS.json"]),R.reproduction.complete_input));
 ok("source_checker_pin",eq(H(files["check_source.cjs"]),R.reproduction.source_checker_pin));
 ok("report_checker_pin",eq(H(files["check_report.cjs"]),R.reproduction.report_contract_checker_pin));
 ok("hash_runtime_pin",eq(H(files["hash_runtime.cjs"]),R.reproduction.hash_runtime_pin));
 const s=checkTask21CurrentWrappers(I,H),c=checkTask21Report(R,I,H);
 ok("source_result_exact",eq(s,JSON.parse(files["CHECKS.json"])));
 ok("contract_result_exact",eq(c,JSON.parse(files["REPORT_CONTRACT_CHECKS.json"])));
 ok("all_checks_pass",s.checks_failed===0&&c.checks_failed===0);
 return{schema:"p196-task21-current-independent-returned-reproduction-v1",status:"PASS",source_core:I.source_core,source_checks_passed:s.checks_passed,report_contract_checks_passed:c.checks_passed,checks_failed:0,artifact_binding_checks:bindings,complete_ordinary_references:I.references.length,old_suite_replays:0,author_checker_executions:0,lean_compiler_invocations:0,native_processes:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0};
}
module.exports={runReturnedTask21Review};
