function reproduceCompositionSourceReview(files){
 const D=new Function(files["streaming_digests.js"]+"\nreturn makeStreamingDigests;")()(),H=new Function("D",files["hash_text.js"]+"\nreturn hashText;")(D),P=new Function(files["declarations.js"]+"\nreturn declarations;")(),U=new Function(files["source_helpers.js"]+"\nreturn {stable,same,fullAudit};")();
 const manifest=JSON.parse(files["REVIEW_INPUTS_MANIFEST.json"]),program=JSON.parse(files["REVIEW_PROGRAM.json"]),verified=[];
 const verify=(path,pin)=>{const h=H(files[path]);if(h.bytes!==pin.bytes||h.sha256!==pin.sha256||h.git_blob!==pin.git_blob)throw Error("whole file pin mismatch: "+path);verified.push(path);};
 for(const part of manifest.parts)verify(part.path,part);
 const inputText=manifest.parts.map(x=>files[x.path]).join(""),ip=H(inputText);
 if(!U.same(ip,manifest.whole))throw Error("complete assembled input mismatch");
 const i=JSON.parse(inputText),entry=program.checker_entry;
 if(!["reviewWidthPositiveClock","reviewSelectedGrowth"].includes(entry))throw Error("unexpected static checker");
 const review=new Function(files["check_review.js"]+"\nreturn "+entry+";")(),o=review(i,H,P,U);
 if(o.checks_failed||!U.same(o,JSON.parse(files["CHECK_RESULTS.json"])))throw Error("current source/API checks differ");
 const f=JSON.parse(files["MATHEMATICAL_FINDINGS.json"]),c=JSON.parse(files["REVIEW_CONTEXT.json"]),e=JSON.parse(files["REPORT_EVIDENCE_BINDINGS.json"]);
 verify(e.input_manifest.path,e.input_manifest);for(const x of e.files)verify(x.path,x);
 const make=new Function(files["build_report.js"]+"\nreturn makeCompositionSourceReport;")(),check=new Function(files["check_report.js"]+"\nreturn checkCompositionSourceReport;")();
 const k=check(make(i,o,f,c,e,null),i,o,f,H,U);
 if(k.checks_failed||!U.same(k,JSON.parse(files["REPORT_CONTRACT_CHECKS.json"])))throw Error("report contract checks differ");
 const report=make(i,o,f,c,e,{checks_passed:k.checks_passed,checks_failed:0}),text=JSON.stringify(report,null,2)+"\n";
 if(text!==files["COMBINED_REVIEW.json"])throw Error("complete report bytes differ");
 return{schema:"p196-composition-source-review-reproduction-v1",status:"PASS",reviewed_commit:i.config.pair,module:i.config.module,input:ip,report:H(text),input_parts:manifest.parts.length,complete_pin_checks:verified.length,source_api_checks:o.checks_passed,report_contract_checks:k.checks_passed,checks_failed:0,mathematical_findings:f.findings_count,report_bytes_exact:true,author_checkers_invoked:0,accepted_proof_reexecutions:0,scalar_census_invocations:0,lean_invocations:0,native_actions:0,original_endpoint_actions:0,binary_reads:0,intake_invocations:0,ref_mutations:0};
}
