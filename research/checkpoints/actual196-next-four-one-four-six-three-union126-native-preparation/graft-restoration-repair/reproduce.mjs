export function reproduce(texts,artifacts){
 const common=s=>{const module={exports:{}};Function("module",s)(module);return module.exports;};
 const base=common(artifacts["hash_runtime.cjs"]).H,memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,base(s));return memo.get(s);};
 const input=JSON.parse(artifacts["INPUTS.json"]),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 if(Object.keys(texts).length!==input.reference_count)throw Error("Exact complete ordinary input set required");
 const reference_checks=input.references.map(r=>({alias:r.alias,pass:typeof texts[r.alias]==="string"&&pin(H(texts[r.alias]),r)}));
 if(reference_checks.some(x=>!x.pass))throw Error("Whole input pin mismatch");
 const result=common(artifacts["check_repair.cjs"]).check(texts,H);
 return{schema:"p196-next-four-physical-graft-returned-reproduction-v1",repair_commit:input.repair_commit,checks_passed:result.checks_passed+reference_checks.length,checks_failed:result.checks_failed,source_checks_passed:result.checks_passed,source_checks_failed:result.checks_failed,reference_checks,result,original_requests:0,archive_requests:0,opaque_body_reads:0,native_executions:0,accepted_replays:0,ref_mutations:0};
}
