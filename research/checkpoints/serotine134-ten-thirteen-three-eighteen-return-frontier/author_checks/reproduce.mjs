import { readFileSync } from "node:fs";
const read=name=>readFileSync(name,"utf8");
const H=Function(read("hash_runtime.cjs")+"\nreturn hashText;")();
const I=JSON.parse(read("INPUTS.json")),R=JSON.parse(read("AUTHOR_REPORT.json"));
for(const [name,pin] of Object.entries(R.reproduction.files)){
  if(JSON.stringify(H(read(name)))!==JSON.stringify(pin))throw Error("Publication pin differs: "+name);
}
const actual=Function(read("check_source.cjs")+"\nreturn checkAuthor;")()(I,H);
if(actual.checks_failed||JSON.stringify(actual)!==JSON.stringify(JSON.parse(read("CHECKS.json"))))throw Error("Current complete author checks differ");
if(R.role!=="SOURCE_AUTHOR"||R.source.commit!==I.source_core||R.audit.commit!==I.source_core||R.binding_commit!==I.binding||R.native_acceptance!==false||R.independent_review_claimed!==false)throw Error("Author attribution or origin differs");
console.log(JSON.stringify({schema:"p196-ten-thirteen-three-eighteen-returned-author-v1",status:"AUTHOR_SOURCE_API_PASS_NATIVE_PENDING",source_core:I.source_core,binding:I.binding,checks_passed:actual.checks_passed,checks_failed:actual.checks_failed,complete_checks_pin:H(JSON.stringify(actual,null,2)+"\n"),reference_count:actual.reference_count,reference_bytes:actual.reference_bytes,source:R.source,audit:R.audit,native_processes:0,scalar_diagnostic_reexecutions:0,new_scalar_enumerations:0,old_proof_suite_executions:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0,workflow_mutations:0}));
