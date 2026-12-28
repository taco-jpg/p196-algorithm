export function reproduce(texts,artifacts){
 const common=s=>{const m={exports:{}};new Function("module",s)(m);return m.exports;};
 const rawH=common(artifacts["hash_runtime.cjs"]).H,memo=new Map(),H=s=>{if(!memo.has(s))memo.set(s,rawH(s));return memo.get(s);};
 const m=JSON.parse(artifacts["INPUTS.json"]),eq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 if(Object.keys(texts).length!==m.reference_count)throw Error("Exact complete ordinary input set required");
 const inputChecks=m.references.map(r=>({alias:r.alias,pass:typeof texts[r.alias]==="string"&&eq(H(texts[r.alias]),r)}));
 const artifactChecks=Object.entries(m.artifact_pins).map(([name,p])=>({name,pass:typeof artifacts[name]==="string"&&eq(H(artifacts[name]),p)}));
 if([...inputChecks,...artifactChecks].some(x=>!x.pass))throw Error("Input/artifact pin mismatch");
 const records=Object.fromEntries(m.references.map(r=>[r.alias,{ref:r.ref,path:r.path,content:texts[r.alias],hash:H(texts[r.alias]),complete:true}]));
 const I={...m.context,records,actual:JSON.parse(artifacts["ACTUAL_GIT_EVIDENCE.json"])};
 const current=common(artifacts["check_current.cjs"]).check(I,H);
 const report=common(artifacts["check_report.cjs"]).checkReport(JSON.parse(artifacts["CONTROL_REVIEW.json"]),JSON.parse(texts.boundContract));
 return {schema:"p196-current-clock-retry-review-returned-v1",current_checks:current.checks_passed,report_contract_checks:report.passed,input_checks:inputChecks.length,artifact_checks:artifactChecks.length,checks_passed:current.checks_passed+report.passed+inputChecks.length+artifactChecks.length,checks_failed:current.checks_failed+report.failed,current,report,inputChecks,artifactChecks,original_requests:0,parser_invocations:0,native_processes:0};
}
