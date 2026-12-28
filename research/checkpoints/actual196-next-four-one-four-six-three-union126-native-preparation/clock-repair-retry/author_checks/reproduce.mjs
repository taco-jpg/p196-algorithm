export function reproduce(texts,artifacts){
 const common=s=>{const module={exports:{}};Function("module",s)(module);return module.exports;};
 const rawH=common(artifacts["hash_runtime.cjs"]).H,memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,rawH(s));return memo.get(s);};
 const manifest=JSON.parse(artifacts["INPUTS.json"]),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 if(Object.keys(texts).length!==manifest.reference_count)throw Error("Exact complete ordinary input aliases required");
 const input_checks=manifest.references.map(r=>({alias:r.alias,pass:typeof texts[r.alias]==="string"&&pin(H(texts[r.alias]),r)}));
 const executable_checks=Object.entries(manifest.executable_files).map(([name,p])=>({name,pass:typeof artifacts[name]==="string"&&pin(H(artifacts[name]),p)}));
 if([...input_checks,...executable_checks].some(x=>!x.pass))throw Error("Whole current input or executable pin mismatch");
 const source=common(artifacts["check_source.cjs"]).check(texts,H);
 return {schema:"p196-next-four-clock-retry-returned-author-reproduction-v1",source_commit:manifest.source_commit,binding_commit:manifest.binding_commit,
 source_checks_passed:source.checks_passed,source_checks_failed:source.checks_failed,reference_checks:input_checks.length,executable_checks:executable_checks.length,
 checks_passed:source.checks_passed+input_checks.length+executable_checks.length,checks_failed:source.checks_failed,
 input_checks,executable_checks,source,original_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,workflow_mutations:0};
}
