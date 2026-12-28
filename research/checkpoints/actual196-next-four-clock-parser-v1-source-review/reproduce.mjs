export function reproduce(texts,artifacts){
 const common=s=>{const m={exports:{}};new Function("module",s)(m);return m.exports;},rawH=common(artifacts["hash_runtime.cjs"]).H,memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,rawH(s));return memo.get(s);};
 const m=JSON.parse(artifacts["INPUTS.json"]),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 if(Object.keys(texts).length!==m.reference_count)throw Error("Exact complete ordinary inputs required");
 const inputChecks=m.references.map(r=>({alias:r.alias,pass:typeof texts[r.alias]==="string"&&pin(H(texts[r.alias]),r)})),artifactChecks=Object.entries(m.artifact_pins).map(([name,p])=>({name,pass:typeof artifacts[name]==="string"&&pin(H(artifacts[name]),p)}));
 if([...inputChecks,...artifactChecks].some(x=>!x.pass))throw Error("Exact input/artifact pin mismatch");
 const records=Object.fromEntries(m.references.map(r=>[r.alias,{ref:r.ref,path:r.path,content:texts[r.alias],hash:H(texts[r.alias]),complete:true}]));
 const I={...m.context,records,actual:JSON.parse(artifacts["ACTUAL_GIT_EVIDENCE.json"])},source=common(artifacts["check_source.cjs"]).check(I,H),contract=common(artifacts["check_report.cjs"]).checkReport(JSON.parse(artifacts["PARSER_SOURCE_REVIEW.json"]),JSON.parse(texts["core:PARSER_CONTRACT.json"]),JSON.parse(texts["core:PARSER_DELTA.json"]),I.source);
 return {schema:"p196-parser-review-returned-v1",source_checks:source.checks_passed,report_contract_checks:contract.passed,input_checks:inputChecks.length,artifact_checks:artifactChecks.length,checks_passed:source.checks_passed+contract.passed+inputChecks.length+artifactChecks.length,checks_failed:source.checks_failed+contract.failed,source,contract,inputChecks,artifactChecks,actual_parser_invocations:0,synthetic_parser_invocations:0,original_requests:0,native_processes:0};
}
