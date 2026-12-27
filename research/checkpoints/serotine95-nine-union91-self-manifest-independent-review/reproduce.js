function reproduceReview(readText,H){
 const manifest=JSON.parse(readText("INPUTS_MANIFEST.json"));
 const equalPin=(body,p)=>{const q=H(body);if(q.bytes!==p.bytes||q.sha256!==p.sha256||q.git_blob!==p.git_blob)throw Error("Input pin mismatch: "+(p.path||"frame"));};
 const chunks=manifest.frame.parts.map(p=>{const s=readText(p.path);equalPin(s,p);return s;});
 const joined=chunks.join("");equalPin(joined,manifest.frame);
 const dictionary={};for(const p of manifest.text_entries){const s=readText(p.path);equalPin(s,p);if(Object.hasOwn(dictionary,p.git_blob))throw Error("Duplicate input text");dictionary[p.git_blob]=s;}
 function unpack(x){if(Array.isArray(x))return x.map(unpack);if(x&&typeof x==="object"){if(Object.keys(x).length===1&&Object.hasOwn(x,"$review_text_ref")){if(!Object.hasOwn(dictionary,x.$review_text_ref))throw Error("Missing complete text");return dictionary[x.$review_text_ref];}return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,unpack(v)]));}return x;}
 const F=unpack(JSON.parse(joined));equalPin(JSON.stringify(F),manifest.fixture_pin);
 const R=Function("H",readText("review_helpers.js")+"\nreturn reviewHelpers(H);")(H);
 const delta=Function(readText("runtime_delta.js")+"\nreturn runtimeDelta;")();
 const source=Function("E","H","R","runtimeDelta",readText("check_current.js")+"\nreturn checkPublishedRepair(E,H,R,runtimeDelta);")(F.evidence,H,R,delta);
 const checkContract=Function(readText("check_report_contract.js")+"\nreturn checkReportContract;")();
 const built=Function("F","source","H","R","checkReportContract",readText("make_report.js")+"\nreturn buildPublishedReport(F,source,H,R);")(F,source,H,R,checkContract);
 const expect=(name,value)=>{if(readText(name)!==JSON.stringify(value,null,2)+"\n")throw Error("Reproduced output differs: "+name);};
 expect("INDEPENDENT_CHECKS.json",source);expect("REPORT_CONTRACT_CHECKS.json",built.contract);expect("CONTROL_REVIEW.json",built.report);expect("EXACT_RUNTIME_DELTA.json",source.runtime_delta);expect("FINDINGS.json",F.evidence.findings);expect("MEMBER_ACCOUNTING.json",F.evidence.accounting);
 const author=Function(F.author_files["run_returned.js"]+"\nreturn runReturnedRepair;")()(F.author_files);
 const binding=Function(F.binding_files["restoration_revision/run_binding_returned.js"]+"\nreturn runReturnedBinding;")()(F.binding_files);
 if(!R.same(author,F.evidence.author_reproduction)||!R.same(binding,F.evidence.author_binding_reproduction))throw Error("Separate author reproduction differs");
 if(source.checks_failed||built.contract.checks_failed||author.checks_failed||binding.checks_failed)throw Error("Checks failed");
 return{schema:"p196-current-self-manifest-review-reproduction-v1",status:"PASS",independent_source_checks:source.checks_passed,independent_report_contract_checks:built.contract.checks_passed,independent_checks_failed:0,separate_author_checks:author.checks_passed,separate_binding_checks:binding.checks_passed,input_frame_parts:manifest.frame.parts.length,input_complete_texts:manifest.text_entries.length,python_or_lean_execution:false,native_execution:false,original_or_payload_requests:false};
}
