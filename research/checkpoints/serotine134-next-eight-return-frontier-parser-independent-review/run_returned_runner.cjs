"use strict";
function runReturnedReview(F){
 const white=new Set(["hash_runtime.cjs","check_source.cjs","check_report.cjs"]);
 const load=n=>{if(!white.has(n)||typeof F[n]!=="string")throw Error("Unexpected review module "+n);const m={exports:{}};Function("module","exports",F[n])(m,m.exports);return m.exports;};
 const H=load("hash_runtime.cjs").H,manifest=JSON.parse(F["INPUTS_MANIFEST.json"]),pins=JSON.parse(F["REPRODUCTION_FILES.json"]).files;
 const c=x=>Array.isArray(x)?x.map(c):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,c(x[k])])):x,e=(a,b)=>JSON.stringify(c(a))===JSON.stringify(c(b));
 const checks=[];let inputText="";
 for(const p of manifest.parts){const body=F[p.path],pin={bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};if(typeof body!=="string"||!e(H(body),pin))throw Error("Input-part hash mismatch "+p.path);const x=JSON.parse(body);if(x.index!==p.index||typeof x.text!=="string")throw Error("Input-part sequence mismatch");inputText+=x.text;checks.push({name:"whole_returned_part:"+p.path,pass:true});}
 checks.push({name:"whole_reconstructed_input",pass:e(H(inputText),manifest.complete_input_pin)});
 for(const [name,pin]of Object.entries(pins))checks.push({name:"whole_returned_file:"+name,pass:typeof F[name]==="string"&&e(H(F[name]),pin)});
 if(checks.some(x=>!x.pass))throw Error("Returned review artifact mismatch");
 const I=JSON.parse(inputText),R=JSON.parse(F["PARSER_REVIEW.json"]);
 const source=load("check_source.cjs").reviewRecoveredParser(I,H),contract=load("check_report.cjs").checkReport(R,I,H,F["check_source.cjs"]);
 checks.push({name:"exact_saved_source_result",pass:e(source,JSON.parse(F["CHECKS.json"]))});
 checks.push({name:"exact_saved_report_result",pass:e(contract,JSON.parse(F["REPORT_CHECKS.json"]))});
 return {schema:"p196-next-eight-parser-returned-independent-review-v1",source_commit:I.reviewed_core,author_final:I.author_final,source,contract,
 checks_passed:source.checks_passed+contract.checks_passed,checks_failed:source.checks_failed+contract.checks_failed,
 artifact_checks:checks,artifact_checks_passed:checks.filter(x=>x.pass).length,artifact_checks_failed:checks.filter(x=>!x.pass).length,
 candidate_parser_loaded:false,parser_function_evaluations:0,actual_parser_invocations:0,synthetic_parser_invocations:0,
 original_requests:0,archive_requests:0,opaque_body_reads:0,native_processes:0,old_suite_reexecutions:0,
 execution_scope:"Only the complete returned source-review checker, report checker and hash helper are evaluated. Candidate transcript parser remains text."};
}
module.exports={runReturnedReview};
