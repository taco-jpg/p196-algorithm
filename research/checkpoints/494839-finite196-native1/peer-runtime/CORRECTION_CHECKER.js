function reviewCompactFinite196Correction(x,H){
const checks=[];const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});const d=x.inverse.data;
eq("exact preserved known finding",d.peer_finding,"1f8761e09a5434262dd878f4605cbb31f21c31a8");
eq("exact old controller pin",d.before.controller,x.beforeController.pin);
eq("exact old controller whole body",d.before.controller_whole,x.beforeController.raw);
eq("exact new controller pin",d.after.controller,x.afterController.pin);
eq("exact new controller whole body",d.after.controller_whole,x.afterController.raw);
eq("exact old workflow pin",d.before.workflow,x.beforeWorkflow.pin);
eq("exact old workflow whole body",d.before.workflow_whole,x.beforeWorkflow.raw);
eq("exact new workflow pin",d.after.workflow,x.afterWorkflow.pin);
eq("exact new workflow whole body",d.after.workflow_whole,x.afterWorkflow.raw);
eq("one whole controller forward edit",x.beforeController.raw.replace(d.exact_change.before,d.exact_change.after),x.afterController.raw);
eq("one whole controller reverse edit",x.afterController.raw.replace(d.exact_change.after,d.exact_change.before),x.beforeController.raw);
eq("only workflow pin forward rebind",x.beforeWorkflow.raw.replace(JSON.stringify(x.beforeController.pin),JSON.stringify(x.afterController.pin)),x.afterWorkflow.raw);
eq("only workflow pin reverse rebind",x.afterWorkflow.raw.replace(JSON.stringify(x.afterController.pin),JSON.stringify(x.beforeController.pin)),x.beforeWorkflow.raw);
eq("manifest unchanged",d.manifest,x.manifest.pin);
eq("source driver API changes",d.source_driver_API_changes,0);
eq("compiler gate changes",d.compiler_gate_changes,0);
eq("native invocations",d.native_invocations,0);
return{schema:"P196_FINITE196_NATIVE1_FINAL_CORRECTION_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
