function verifyFreezeDelta(before,after,delta,H){
const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function replaceOne(s,a,b){if(s.split(a).length!==2)throw Error("Nonunique exact change");return s.replace(a,b);}
for(let i=0;i<delta.changes.length;i++){
 const d=delta.changes[i],key=["authority","controller","workflow"][i];
 let s=before[key];for(const e of d.changes)s=replaceOne(s,e.before,e.after);
 checks.push({id:"forward:"+key,pass:s===after[key]});
 for(const e of [...d.changes].reverse())s=replaceOne(s,e.after,e.before);
 checks.push({id:"inverse:"+key,pass:s===before[key]});
 const core=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 checks.push({id:"before-pin:"+key,pass:same(core(H.pin(before[key])),core(d.before))});
 checks.push({id:"after-pin:"+key,pass:same(core(H.pin(after[key])),core(d.after))});
}
const a=JSON.parse(after.authority),prior=JSON.parse(before.authority),restored={...a,status:prior.status,execution_authorized:prior.execution_authorized};
checks.push({id:"authority-only-two-fields",pass:same(restored,prior)});
checks.push({id:"target-checker-remain-disabled",pass:a.target_execution_authorized===false&&a.checker_execution_authorized===false});
checks.push({id:"native-counts-zero",pass:a.source_compiler_calls===0&&a.provider_compiler_calls===0&&a.checker_calls===0});
const core=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
checks.push({id:"controller-authority-binding",pass:same(core(JSON.parse(after.controller.match(/^AUTHORITY_PIN=(\{[^\n]+\})$/m)[1])),core(H.pin(after.authority)))});
checks.push({id:"workflow-controller-binding",pass:same(core(JSON.parse(after.workflow.match(/^ +CONTROLLER_PIN=(\{[^\n]+\})$/m)[1])),core(H.pin(after.controller)))});
checks.push({id:"existing-stage-paths-only",pass:delta.stage_files.length===7&&!delta.stage_files.some(x=>x.path.endsWith("/ACTIVATE.json"))});
checks.push({id:"proposal-unselected",pass:delta.status==="PROPOSED_BYTE_BINDINGS_ONLY_NOT_SELECTED_OR_ACTIVATED"&&delta.ref_mutations===0&&delta.native_calls===0});
return{schema:"P196_ROOT972_COPY125_FREEZE_DELTA_COMPARISONS_V1",comparisons:checks.length,failed:checks.filter(x=>!x.pass).length,checks,python_execution:0,workflow_execution:0,activation:0};
}
return verifyFreezeDelta;