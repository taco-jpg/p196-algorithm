export function reproduce(texts,artifacts){
 const common=source=>{const module={exports:{}};Function("module",source)(module);return module.exports;};
 const baseHash=common(artifacts["hash_runtime.cjs"]).H,memo=new Map();
 const H=raw=>{if(!memo.has(raw))memo.set(raw,baseHash(raw));return memo.get(raw);};
 const inputs=JSON.parse(artifacts["INPUTS.json"]);
 if(Object.keys(texts).length!==inputs.reference_count)throw Error("Complete exact input alias set required");
 const inputChecks=inputs.references.map(r=>{const s=texts[r.alias],p=typeof s==="string"?H(s):null;return {alias:r.alias,pass:p!==null&&["bytes","sha256","git_blob"].every(k=>p[k]===r[k])};});
 if(inputChecks.some(x=>!x.pass))throw Error("Complete input pin mismatch");
 const check=common(artifacts["check_source.cjs"]);
 const source=check(texts,H);
 const negative=common(artifacts["check_negative.cjs"])(texts,H,check);
 return {schema:"p196-next-four-current-author-returned-reproduction-v1",source_commit:inputs.source_commit,binding_commit:inputs.binding_commit,input_checks:inputChecks.length,input_bytes:inputs.reference_bytes,source_checks_passed:source.checks_passed,negative_checks_passed:negative.checks_passed,checks_passed:inputChecks.length+source.checks_passed+negative.checks_passed,checks_failed:0,inputChecks,source,negative,original_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,accepted_proof_processes:0,native_processes:0,ref_mutations:0};
}
