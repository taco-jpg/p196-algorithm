export function reproduce(texts,artifacts){
 const common=source=>{const module={exports:{}};Function("module",source)(module);return module.exports;};
 const baseHash=common(artifacts["hash_runtime.cjs"]).H,memo=new Map();
 const H=raw=>{if(!memo.has(raw))memo.set(raw,baseHash(raw));return memo.get(raw);};
 const inputs=JSON.parse(artifacts["INPUTS.json"]);
 if(Object.keys(texts).length!==inputs.reference_count)throw Error("Complete exact input alias set required");
 const inputChecks=inputs.references.map(ref=>{const raw=texts[ref.alias],p=typeof raw==="string"?H(raw):null;return {alias:ref.alias,pass:p!==null&&["bytes","sha256","git_blob"].every(k=>p[k]===ref[k])};});
 if(inputChecks.some(x=>!x.pass))throw Error("Complete current input pin mismatch");
 const source=common(artifacts["check_source.cjs"]).check(texts,H);
 const binding=common(artifacts["check_binding.cjs"]).check(texts,H,inputs);
 return {schema:"p196-task42-current-author-returned-reproduction-v1",source_commit:inputs.source_commit,binding_commit:inputs.binding_commit,input_checks:inputChecks.length,input_bytes:inputs.reference_bytes,source_checks_passed:source.checks_passed,source_checks_failed:source.checks_failed,binding_checks_passed:binding.checks_passed,binding_checks_failed:binding.checks_failed,checks_passed:inputChecks.length+source.checks_passed+binding.checks_passed,checks_failed:source.checks_failed+binding.checks_failed,inputChecks,source,binding,original_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,accepted_proof_processes:0,native_processes:0,ref_mutations:0};
}
