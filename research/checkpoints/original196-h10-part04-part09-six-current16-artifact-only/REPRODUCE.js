function reproduceH10Current16Core(T,H){
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x,eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const checks=[],ck=(t,n)=>{checks.push({label:n,pass:!!t});if(!t)throw Error(n);};
 const block=(t,n)=>{const a=t.split("\n"),s=a.findIndex(x=>new RegExp("^(?:def|class) "+n+"[(:]").test(x));if(s<0)throw Error(n);let e=s+1;while(e<a.length&&(!/^\S/.test(a[e])||/^#/.test(a[e])))e++;return a.slice(s,e).join("\n")+"\n";};
 const jc=(t,n)=>{const p=t.indexOf(n+" = json.loads("),z=t.slice(p+(n+" = json.loads(").length);if(p<0)throw Error(n);return z.startsWith("r'''")?JSON.parse(z.slice(4,z.indexOf("'''",4))):JSON.parse(JSON.parse(z.split("\n")[0].slice(0,z.split("\n")[0].lastIndexOf(")"))));};
 const d=JSON.parse(T.current_delta),M=JSON.parse(T.current_manifest),P=JSON.parse(T.current_providers),K=JSON.parse(T.current_catalog);
 ck(eq(H(T.basis_controller),d.basis)&&eq(H(T.current_controller),d.result),"exact before/after full identities");
 let forward=T.basis_controller;
 for(const [i,op]of d.operations.entries()){ck(forward.slice(op.offset,op.offset+op.before.length)===op.before,"forward span"+i);forward=forward.slice(0,op.offset)+op.after+forward.slice(op.offset+op.before.length);}
 ck(forward===T.current_controller,"whole forward equality");
 let inverse=T.current_controller;
 for(const [i,op]of [...d.operations].reverse().entries()){ck(inverse.slice(op.offset,op.offset+op.after.length)===op.after,"inverse span"+i);inverse=inverse.slice(0,op.offset)+op.before+inverse.slice(op.offset+op.after.length);}
 ck(inverse===T.basis_controller,"whole inverse equality");
 for(const x of d.declarations){const now=block(T.current_controller,x.name);ck(eq(H(now),x.identity),x.name+" current declaration");
  if(x.status!=="ADDED"){const old=block(T.basis_controller,x.name);ck(eq(H(old),x.basis),x.name+" inherited declaration");ck((now===old)===(x.status==="LITERAL"),x.name+" changed/literal classification");}}
 ck(d.operations.length===21&&d.declarations.filter(x=>x.status==="LITERAL").length===57&&d.declarations.filter(x=>x.status==="ADAPTED").length===10&&d.declarations.filter(x=>x.status==="ADDED").length===6&&d.removed.length===0,"complete21span 57literal10adapted6added inventory");
 const budgetFn=Function(T.budget_generator+";return buildCurrent16Budget;")(),budget=JSON.parse(T.current_budget);
 ck(eq(budgetFn({controller:M.controller_identity,catalog:K,providers:P,immutable:budget.immutable_GETs}),budget),"all4096 budget patterns exact regeneration");
 const integration=Function(T.integration_checker+";return checkH10Current16Integration;")();
 const R=integration({controller:T.current_controller,manifest:M,catalog:K,providers:P,texts:{catalog:T.current_catalog,providers:T.current_providers,workflow:T.current_workflow,action:T.current_action,launcher:T.basis_launcher,renderer:T.current_renderer,budget:T.current_budget},basis:T.basis_controller,basisManifest:JSON.parse(T.basis_manifest),oldProviders:JSON.parse(T.providers14),mixed14:T.mixed14_controller,newHelper:T.current14_copy_helper,historicalPolicy:jc(T.mixed14_controller,"ZERO_ENTRY_POLICY"),current14Policy:JSON.parse(T.current_policy),copyInterface:JSON.parse(T.copy_interface),budget,selection:JSON.parse(T.selection)},H);
 ck(eq(R,JSON.parse(T.integration_checks)),"complete209 integration result exact reproduction");
 return{schema:"ENV_H10_CURRENT16_REPRODUCTION_V1",status:"PASS",comparisons:checks.length,checks,integration_comparisons:R.comparisons,python_executed:false,native_processes:0};
}
