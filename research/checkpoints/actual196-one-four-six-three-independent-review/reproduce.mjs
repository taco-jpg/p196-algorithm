export function reproduce(texts,artifacts){
 const common=s=>{const module={exports:{}};Function("module",s)(module);return module.exports;};
 const base=common(artifacts["hash_runtime.cjs"]).H,memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,base(s));return memo.get(s);};
 const manifest=JSON.parse(artifacts["INPUTS.json"]),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 if(Object.keys(texts).length!==manifest.reference_count)throw Error("Exact ordinary reference alias set required");
 const input_checks=manifest.references.map(r=>({alias:r.alias,pass:typeof texts[r.alias]==="string"&&pin(H(texts[r.alias]),r)}));
 const evidence_checks=Object.entries(manifest.review_evidence_files).map(([name,p])=>({name,pass:typeof artifacts[name]==="string"&&pin(H(artifacts[name]),p)}));
 if([...input_checks,...evidence_checks].some(x=>!x.pass))throw Error("Complete review input pin mismatch");
 const source=common(artifacts["check_source.cjs"]).check(texts,H,JSON.parse(artifacts["ACTUAL_CUSTODY.json"]));
 const report=common(artifacts["check_report.cjs"]).check(JSON.parse(artifacts["COMBINED_REVIEW.json"]),texts,source,H,artifacts);
 return{schema:"p196-one-four-six-three-returned-independent-reproduction-v1",source_commit:manifest.source_commit,source_checks_passed:source.checks_passed,source_checks_failed:source.checks_failed,report_contract_checks_passed:report.checks_passed,report_contract_checks_failed:report.checks_failed,complete_reference_checks:input_checks.length,complete_evidence_checks:evidence_checks.length,checks_passed:source.checks_passed+report.checks_passed+input_checks.length+evidence_checks.length,checks_failed:source.checks_failed+report.checks_failed,input_checks,evidence_checks,source,report,original_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,author_checker_executions:0,scalar_census_executions:0,native_processes:0,accepted_replays:0,ref_mutations:0};
}
