function reproduceNamespaceRepairReview(read){
 const j=x=>JSON.stringify(x,null,2)+"\n",make=new Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")(),H=new Function("D",read("hash_text.js")+"\nreturn hashText;")(make()),parse=new Function(read("declarations.js")+"\nreturn declarations;")(),U=new Function(read("source_helpers.js")+"\nreturn {stable,same,assignment,forward,fullAudit,semanticChanges};")();
 const manifest=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json")),samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const input=manifest.parts.map(x=>{const s=read(x.path);if(!samePin(H(s),x))throw Error("Input part "+x.path);return s;}).join("");
 if(!samePin(H(input),manifest.whole))throw Error("Complete input");
 const I=JSON.parse(input),check=new Function(read("check_review.js")+"\nreturn reviewNamespacePacket;")(),R=check(I,H,parse,U);
 if(R.checks_failed||j(R)!==read("CHECK_RESULTS.json"))throw Error("Current source/API checks");
 const E=JSON.parse(read("REPORT_EVIDENCE_BINDINGS.json"));for(const e of E)if(!samePin(H(read(e.path)),e))throw Error("Evidence "+e.path);
 const B=new Function(read("build_report.js")+"\nreturn {buildNamespaceRepairReport,checkNamespaceRepairReport};")(),report=B.buildNamespaceRepairReport(I,R,H,E),C=B.checkNamespaceRepairReport(report,I,R,H);
 if(C.checks_failed||j(C)!==read("REPORT_CONTRACT_CHECKS.json"))throw Error("Current report contract checks");
 report.report_contract_checks={checks_passed:C.checks_passed,checks_failed:C.checks_failed};
 if(j(report)!==read("COMBINED_REVIEW.json"))throw Error("Whole current report");
 return {schema:"p196-two-sixteen-audit-namespace-independent-reproduction-v1",status:"EXACT_COMPLETE_INPUT_REPRODUCTION_PASS",source_api_checks_passed:R.checks_passed,source_api_checks_failed:R.checks_failed,report_contract_checks_passed:C.checks_passed,report_contract_checks_failed:C.checks_failed,input_parts:manifest.parts.length,complete_input:manifest.whole,report:H(read("COMBINED_REVIEW.json")),source_origin:I.current.pair,audit_origin:I.current.pair,author_checker_reexecutions:0,prior_review_checker_reexecutions:0,lean_executions:0,accepted_proof_replays:0,scalar_census_invocations:0,native_actions:0,original_endpoint_requests:0,binary_reads:0,intake_invocations:0,ref_mutations:0};
}
