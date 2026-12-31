function checkGuard14Freeze(F,H){
const checks=[];const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p});
const ia=JSON.parse(F.authorAuthority),fa=JSON.parse(F.frozenAuthority),inv=F.inverse;
const expectedAuthority=JSON.parse(F.authorAuthority);expectedAuthority.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";expectedAuthority.execution_authorized=true;
eq("exact two authority assignments",fa,expectedAuthority);eq("serialized authority bytes",F.frozenAuthority,JSON.stringify(expectedAuthority,null,2)+"\n");
function once(text,before,after){if(text.split(before).length!==2)throw Error("Freeze expression must occur once");return text.replace(before,after);}
let expectedController=once(F.authorController,'PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"');
expectedController=once(expectedController,"AUTHORITY_PIN="+JSON.stringify(F.authorAuthorityPin),"AUTHORITY_PIN="+JSON.stringify(F.frozenAuthorityPin));
eq("exact two controller assignments",F.frozenController,expectedController);
const expectedWorkflow=once(F.authorWorkflow,"CONTROLLER_PIN="+JSON.stringify(F.authorControllerPin),"CONTROLLER_PIN="+JSON.stringify(F.frozenControllerPin));
eq("exact one workflow assignment",F.frozenWorkflow,expectedWorkflow);
eq("inverse assignment count",inv.assignment_count,5);eq("inverse change count",inv.changes.length,5);
for(const [key,oldRaw,newRaw,oldPin,newPin]of [
["authority",F.authorAuthority,F.frozenAuthority,F.authorAuthorityPin,F.frozenAuthorityPin],
["controller",F.authorController,F.frozenController,F.authorControllerPin,F.frozenControllerPin],
["workflow",F.authorWorkflow,F.frozenWorkflow,F.authorWorkflowPin,F.frozenWorkflowPin]]){
eq(key+" inverse before bytes",inv[key].before_text,oldRaw);eq(key+" inverse after bytes",inv[key].after_text,newRaw);
eq(key+" before pin",inv[key].before,oldPin);eq(key+" after pin",inv[key].after,newPin);
eq(key+" actual before hash",H.textPin(oldRaw),oldPin);eq(key+" actual after hash",H.textPin(newRaw),newPin);
}
eq("manifest remains fixed",inv.manifest,F.manifestPin);eq("selection remains fixed",inv.selection,F.selectionPin);
eq("interface remains exact",inv.interface,F.interfacePin);eq("source identity vector unchanged",fa.source_ids,ia.source_ids);
eq("frozen source count",fa.source_ids.length,9);ok("no source execution or ref mutation by freeze",inv.source_execution===0&&inv.provider_replay===0&&inv.ref_mutation===0);
return{schema:"P196_ORIGINAL_GUARD14_EXACT_ROOT_FREEZE_JOIN_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,source_execution:0,provider_replay:0,controller_execution:0,ref_mutation:0};
}
