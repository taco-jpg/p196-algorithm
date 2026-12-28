import { readFileSync } from "node:fs";
const read=p=>readFileSync(p,"utf8");
const H=Function(read("hash_runtime.cjs")+"\nreturn hashText;")();
const I=JSON.parse(read("INPUTS.json")),R=JSON.parse(read("COMBINED_REVIEW.json"));
for(const [name,pin]of Object.entries(R.reproduction.files))if(JSON.stringify(H(read(name)))!==JSON.stringify(pin))throw Error("Whole-file pin mismatch "+name);
const C=Function(read("check_review.cjs")+"\nreturn checkReview;")()(I,H);
const K=Function(read("check_report.cjs")+"\nreturn checkReport;")()(R,I,H);
if(C.checks_failed||K.checks_failed||JSON.stringify(C)!==JSON.stringify(JSON.parse(read("CHECKS.json")))||JSON.stringify(K)!==JSON.stringify(JSON.parse(read("REPORT_CONTRACT_CHECKS.json"))))throw Error("Current independent result mismatch");
console.log(JSON.stringify({schema:"p196-fourth-four-reflected-carry-returned-independent-v1",status:"SOURCE_API_PASS_NATIVE_PENDING",source_core:I.source_core,source_checks:C.checks_passed,report_contract_checks:K.checks_passed,checks_failed:0,whole_reference_count:C.whole_reference_count,whole_reference_bytes:C.whole_reference_bytes,source:R.source,audit:R.audit,old_review_executions:0,author_checker_executions:0,scalar_executions:0,native_processes:0,original_requests:0,parser_invocations:0}));
