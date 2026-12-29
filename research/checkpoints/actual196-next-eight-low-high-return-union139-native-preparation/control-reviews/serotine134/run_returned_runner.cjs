"use strict";
const fs=require("node:fs"),path=require("node:path");
const {H}=require("./hash_runtime.cjs"),{assemble}=require("./assemble_input.cjs"),{check}=require("./check_current.cjs"),{checkReport}=require("./check_report.cjs");
function run(root){
 const read=name=>fs.readFileSync(path.join(root,name),"utf8"),artifacts=JSON.parse(read("ARTIFACT_PINS.json"));
 for(const [name,pin]of Object.entries(artifacts)){const actual=H(read(name));if(actual.bytes!==pin.bytes||actual.sha256!==pin.sha256||actual.git_blob!==pin.git_blob)throw Error("Artifact pin: "+name);}
 const a=assemble(read),actual=check(a.input),saved=JSON.parse(read("CHECKS_SUMMARY.json"));
 const expected={schema:saved.schema,reviewed_commit:saved.reviewed_commit,checks_passed:saved.checks_passed,checks_failed:saved.checks_failed,groups:saved.groups,checks:saved.parts.flatMap(name=>JSON.parse(read(name)))};
 if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("Returned current-check mismatch");
 const report=JSON.parse(read("CONTROL_REVIEW.json")),contract=JSON.parse(a.input.binding.contract),rr=checkReport(report,contract),savedReport=JSON.parse(read("REPORT_CHECKS.json"));
 if(JSON.stringify(rr)!==JSON.stringify(savedReport))throw Error("Returned report-check mismatch");
 if(actual.checks_failed||rr.checks_failed)throw Error("Current review fails");
 return {status:"PASS",reviewed_commit:actual.reviewed_commit,current_checks:actual.checks_passed,report_checks:rr.checks_passed,failures:0,complete_input_values:a.entry_count,complete_input_parts:a.part_count,input_assembly_checks:a.checks.length,artifact_checks:Object.keys(artifacts).length,source_checks_exact:true,report_checks_exact:true,candidate_programs_executed:0,parser_invocations:0,native_processes:0,original_requests:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0};
}
module.exports={run};
if(require.main===module)process.stdout.write(JSON.stringify(run(__dirname),null,2)+"\n");
