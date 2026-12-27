function reproduceTwoSixteenElevenReview(files){
 const D=new Function(files["streaming_digests.js"]+"\nreturn makeStreamingDigests;")()();
 const H=new Function("D",files["hash_text.js"]+"\nreturn hashText;")(D);
 const P=new Function(files["declarations.js"]+"\nreturn declarations;")();
 const U=new Function(files["source_helpers.js"]+"\nreturn {stable,same,fullAudit};")();
 const manifest=JSON.parse(files["REVIEW_INPUTS_MANIFEST.json"]);
 const verified=[];
 const verify=(path,claim)=>{const actual=H(files[path]);if(actual.bytes!==claim.bytes||actual.sha256!==claim.sha256||actual.git_blob!==claim.git_blob)throw Error("complete pin mismatch: "+path);verified.push({path,...actual});};
 for(const part of manifest.parts)verify(part.path,part);
 const inputText=manifest.parts.map(x=>files[x.path]).join(""),ip=H(inputText);
 if(ip.bytes!==manifest.whole.bytes||ip.sha256!==manifest.whole.sha256||ip.git_blob!==manifest.whole.git_blob)throw Error("assembled input pin mismatch");
 const i=JSON.parse(inputText),review=new Function(files["check_review.js"]+"\nreturn reviewTwoSixteenEleven;")();
 const actual=review(i,H,P,U),expected=JSON.parse(files["CHECK_RESULTS.json"]);
 if(actual.checks_failed!==0||!U.same(actual,expected))throw Error("current static review reproduction differs");
 const findings=JSON.parse(files["MATHEMATICAL_FINDINGS.json"]),context=JSON.parse(files["REVIEW_CONTEXT.json"]),evidence=JSON.parse(files["REPORT_EVIDENCE_BINDINGS.json"]);
 verify(evidence.input_manifest.path,evidence.input_manifest);
 for(const e of evidence.files)verify(e.path,e);
 const make=new Function(files["build_report.js"]+"\nreturn makeTwoSixteenElevenReport;")(),check=new Function(files["check_report.js"]+"\nreturn checkTwoSixteenElevenReport;")();
 const draft=make(i,actual,findings,context,evidence,null),contract=check(draft,i,actual,findings,H,U);
 if(contract.checks_failed!==0||!U.same(contract,JSON.parse(files["REPORT_CONTRACT_CHECKS.json"])))throw Error("report contract reproduction differs");
 const report=make(i,actual,findings,context,evidence,{checks_passed:contract.checks_passed,checks_failed:contract.checks_failed});
 const reportText=JSON.stringify(report,null,2)+"\n";
 if(reportText!==files["COMBINED_REVIEW.json"])throw Error("complete report byte reproduction differs");
 return{schema:"p196-two-sixteen-eleven-independent-serialized-reproduction-v1",status:"PASS",input:ip,report:H(reportText),static_checks:actual.checks_passed,report_contract_checks:contract.checks_passed,checks_failed:0,mathematical_findings:findings.findings_count,complete_pin_checks:verified.length,full_input_parts:manifest.parts.length,checks_and_maps_exact:true,report_bytes_exact:true,author_checkers_executed:0,scalar_census_invocations:0,accepted_proof_reexecutions:0,lean_invocations:0,original_endpoint_actions:0,binary_reads:0,native_actions:0,intake_invocations:0,ref_mutations:0};
}
