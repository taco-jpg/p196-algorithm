function reproduceCurrentSixReview(read){
"use strict";
const fun=name=>new Function("return "+read(name))(),util=fun("evidence_utils.js"),H=s=>{const x=util.pin(s);return{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob_sha1};},samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const manifest=JSON.parse(read("REVIEW_INPUTS_MANIFEST.json"));
if(manifest.parts.length!==manifest.part_count)throw Error("Part count");
const texts=manifest.parts.map(x=>{const s=read(x.path);if(!samePin(H(s),x))throw Error("Input part "+x.path);return s;}),text=texts.join("");
if(!samePin(H(text),manifest.whole))throw Error("Whole input pin");
const U=JSON.parse(text);
const V=fun("build_context.js")(U,H,fun("check_source_contracts.js"),fun("reconstruct_selection.js"),fun("check_core.js"),fun("check_final.js"),fun("check_saved_baseline.js"),fun("python_regions.js"));
if(V.checks_passed!==435||V.checks_failed!==0)throw Error("Independent current checks");
if(JSON.stringify(V,null,2)+"\n"!==read("INDEPENDENT_CHECKS.json"))throw Error("Complete recorded current result");
const scriptNames=["check_source_contracts.js","reconstruct_selection.js","check_core.js","check_final.js","check_saved_baseline.js","build_context.js","build_report.js","check_report_contract.js","python_regions.js","evidence_utils.js"];
const checkerPins=Object.fromEntries(scriptNames.map(name=>[name,H(read(name))]));
const R=fun("build_report.js")(U,V,JSON.parse(read("FINDINGS.json")),manifest.whole,checkerPins);
if(JSON.stringify(R,null,2)+"\n"!==read("COMBINED_REVIEW.json"))throw Error("Exact current report reconstruction");
const C=fun("check_report_contract.js")(R,U,V,H);
if(C.checks_passed!==31||C.checks_failed!==0||JSON.stringify(C,null,2)+"\n"!==read("REPORT_CONTRACT_CHECKS.json"))throw Error("Current report contract");
const author=new Function(U.core_files["preparation/reproduce_six_later_incoming_profiles.js"]+"\nreturn reproduceSixLaterIncoming;")()(path=>{if(!(path in U.core_files))throw Error("Missing author input");return U.core_files[path];});
if(JSON.stringify(author)!==JSON.stringify(U.author_reproduction))throw Error("Actual pure author reproduction");
return{schema:"p196-r126-six-later-incoming-returned-text-reproduction-v1",status:"EXACT_CURRENT_REVIEW_REPRODUCTION_PASS",reviewed_commit:U.identity.core,documentary_final:U.identity.final,independent_checks_passed:435,independent_checks_failed:0,report_contract_checks_passed:31,report_contract_checks_failed:0,author_checks_reproduced:280,author_generated_files:70,complete_inputs:manifest.whole,parts:manifest.part_count,report:H(read("COMBINED_REVIEW.json")),current_native_acceptance:false,native_actions:0,original_endpoint_actions:0,binary_reads:0,ref_mutations:0};
}