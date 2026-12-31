return function(I,H){
const C=[],ck=(name,ok)=>C.push({name,ok:!!ok}),canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canon(a)===canon(b),enc=x=>JSON.stringify(x,null,2)+"\n";
for(const[k,f]of Object.entries(I.files))ck(k+" pin",eq(H.pin(f.body),f.pin));
const D=JSON.parse(I.files.selectionPatch.body),P=JSON.parse(I.files.selectedPlan.body),draft=JSON.parse(I.files.draftPlan.body);
for(const d of D.plan.changes){ck("plan old "+d.key,eq(draft[d.key],d.before));draft[d.key]=d.after;}
ck("whole selected plan forward",enc(draft)===I.files.selectedPlan.body);
for(const k of ["controller","workflow"]){const d=D[k],a=I.files["draft"+(k==="controller"?"Controller":"Workflow")].body,b=I.files["selected"+(k==="controller"?"Controller":"Workflow")].body;ck(k+" unique pin delta",a.split(d.from).length===2&&b.split(d.to).length===2);ck(k+" whole selection inverse",a.replace(d.from,d.to)===b&&b.replace(d.to,d.from)===a);}
const O=JSON.parse(I.files.originalPlan.body);
for(const k of ["original","original_artifact","original_scope","roots","hydration_limits","original_transport_exports","preflight","cleanup_qualification"])ck("unchanged original "+k,eq(P[k],O[k]));
ck("same native execution limits",eq(P.execution.limits,O.execution.limits)&&P.execution.runner_budget_seconds===750&&P.execution.finalization_reserve_seconds===30);
ck("selected exact fresh adapter",eq(P.fresh.adapter,I.files.adapter.pin));
for(const [k,n]of [["config","config"],["guard","guard"],["expected_rebind","rebind"],["input_map_reference","map"]])ck("selected fresh "+k,eq(P.fresh[k],I.files[n].pin));
const M=JSON.parse(I.files.map.body).files;ck("exact67 map rows",M.length===67&&P.fresh.files.length===67);
for(let j=0;j<M.length;j++)ck("fresh row "+j,eq(M[j].pin,P.fresh.files[j].pin)&&M[j].path===P.fresh.files[j].path&&M[j].role===P.fresh.files[j].original_role);
const R=JSON.parse(I.files.rebind.body),R0=JSON.parse(I.files.oldRebind.body);ck("rebind only adapter and config",eq(Object.keys(R).filter(k=>!eq(R[k],R0[k])).sort(),["fresh_adapter","fresh_config"]));
const F=JSON.parse(I.files.finalPlan.body);F.status=P.status;F.execution.authorized=false;ck("final plan exactly authorized freeze",enc(F)===I.files.selectedPlan.body);
for(const k of ["controller","workflow"]){const d=I.freeze[k],a=I.files["selected"+(k==="controller"?"Controller":"Workflow")].body,b=I.files["final"+(k==="controller"?"Controller":"Workflow")].body;ck(k+" final whole inverse",a.replace(d.from,d.to)===b&&b.replace(d.to,d.from)===a);}
const A=JSON.parse(I.files.finalTemplate.body);ck("template exact final tuple",eq(A.controller,I.files.finalController.pin)&&eq(A.workflow,I.files.finalWorkflow.pin)&&eq(A.plan,I.files.finalPlan.pin));ck("template remains unactivated",A.status==="DISABLED_ROOT_SELECTION_REQUIRED"&&A.stage_commit===null&&A.independent_control_review===null);
const wl0=I.files.originalWorkflow.body.split("\n"),wl1=I.files.draftWorkflow.body.split("\n");ck("workflow only five explicit lines",wl0.length===wl1.length&&eq(wl1.flatMap((v,i)=>v===wl0[i]?[]:[i+1]),[1,6,26,28,82]));
ck("draft control review96 pass",I.draftResult.checked===96&&I.draftResult.failed===0);
ck("actual original unentered",I.adoption.failed===0&&I.adoption.observed.source_entry_status==="UNENTERED"&&P.original_attempt.source_consumption==="UNENTERED");
ck("repair source peer307 pass",I.repairPeer.checked===307&&I.repairPeer.failed===0);
ck("unchanged source646",P.source_git_blob==="646137d668645465989a23a11863737669216e09"&&P.source_git_blob===O.source_git_blob);
return {schema:"P196_ROOT_REPAIRED646_SELECTED_FREEZE_REVIEW_V1",status:C.every(x=>x.ok)?"PASS_SELECTED_FREEZE_SOURCE_REVIEW":"FAIL",checked:C.length,failed:C.filter(x=>!x.ok).length,checks:C,Python:"NOT_RUN",Lean:"NOT_RUN"};
};