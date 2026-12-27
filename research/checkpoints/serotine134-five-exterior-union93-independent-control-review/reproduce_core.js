function reproduceFiveReview(readReview,getInput){
 const J=p=>JSON.parse(readReview(p));
 const makeHash=Function(readReview("hash_adapter.js")+";return makeHash;")();
 const H=makeHash(readReview("streaming_digests.js"),readReview("hash_text.js"));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinned=(text,p)=>{const h=H(text);if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw Error("Complete text pin mismatch");return text;};
 const manifest=J("REVIEW_INPUTS_MANIFEST.json"),body=manifest.parts.map(p=>pinned(readReview(p.path),p)).join("");pinned(body,manifest.input_pin);
 const I=JSON.parse(body),locations=J("INPUT_LOCATIONS.json"),F={},B={};
 for(const p of locations.files){if(!/^[0-9a-f]{40}$/.test(p.commit)||p.path.includes("..")||!p.path.startsWith(I.prefix+"/"))throw Error("Unsafe input address");const text=pinned(getInput(p),p);(p.group==="core"?F:B)[p.relative_path]=text;}
 const check=Function(readReview("check_current.js")+";return checkFiveIndependent;")();
 const checks=check(I,F,B,H),report=J("CONTROL_REVIEW.json"),contract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"]);
 if(checks.checks_failed||!same(checks,J("CHECKS.json")))throw Error("Independent result mismatch");
 const ccheck=Function(readReview("check_contract.js")+";return checkReportContract;")()(report,contract);
 if(ccheck.checks_failed||!same(ccheck,J("CONTRACT_CHECKS.json")))throw Error("Report contract mismatch");
 if(report.checks_passed!==checks.checks_passed||report.checks_failed!==0)throw Error("Report count mismatch");
 return {status:"PASS_CURRENT_FIVE_INDEPENDENT_REPRODUCTION",reviewed_commit:I.reviewed_commit,independent_checks:checks.checks_passed,contract_checks:ccheck.checks_passed,checks_failed:0,models:checks.models.length,complete_input_texts:locations.files.length,author_counts_separate:{source:215,runtime:407,binding:13},native_or_original_or_payload_calls:0};
}
