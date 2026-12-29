"use strict";
const {H}=require("./hash_runtime.cjs");
const {assembleInput}=require("./assemble_input.cjs");
const {checkParserSource,canonical}=require("./check_parser_source.cjs");
const {checkReport}=require("./check_report_contract.cjs");
function runReturnedRunner(readText){
 const manifest=JSON.parse(readText("INPUTS_MANIFEST.json"));
 const assembled=assembleInput(manifest,readText,H);
 const source=checkParserSource(assembled.input,H);
 const report=JSON.parse(readText("PARSER_REVIEW.json"));
 const contract=checkReport(report,assembled.input,source,H);
 const savedSource=JSON.parse(readText("SOURCE_CHECKS.json"));
 const savedContract=JSON.parse(readText("REPORT_CHECKS.json"));
 const artifacts=JSON.parse(readText("ARTIFACT_PINS.json"));
 const artifactChecks=artifacts.files.map(f=>{const p=H(readText(f.path));return{id:"artifact/"+f.path,pass:p.bytes===f.bytes&&p.sha256===f.sha256&&p.git_blob===f.git_blob};});
 const exact=canonical(source)===canonical(savedSource)&&canonical(contract)===canonical(savedContract);
 if(!exact||source.checks_failed||contract.checks_failed||artifactChecks.some(r=>!r.pass))throw Error("Returned current source reproduction failed");
 return{schema:"p196-r134-returned-current-parser-source-reproduction-v1",source_core:assembled.input.identity.core,binding_commit:assembled.input.identity.binding,source_checks:source.checks_passed,report_contract_checks:contract.checks_passed,checks_passed:source.checks_passed+contract.checks_passed,checks_failed:0,exact_saved_check_arrays:true,complete_input_checks:assembled.checks.length,input_failures:0,artifact_checks:artifactChecks.length,artifact_failures:0,source_result:source,report_result:contract,assembly_checks:assembled.checks,artifact_results:artifactChecks,actual_parser_invocations:0,synthetic_parser_invocations:0,candidate_program_execution:0,old_suite_reexecutions:0,original_requests:0,archive_requests:0,opaque_body_reads:0,native_processes:0,ref_mutations:0};
}
module.exports={runReturnedRunner};
