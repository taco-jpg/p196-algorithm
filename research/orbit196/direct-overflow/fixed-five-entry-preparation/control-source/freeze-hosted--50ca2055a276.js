return function(X){
const H=new Function(X.integrity)(),p=JSON.parse(JSON.stringify(X.plan));
p.status="ROOT_FROZEN_HOSTED_FIXED_FIVE_QUEUE";p.execution.authorized=true;
p.fresh.status="ROOT_SELECTED_FIXED_FIVE_QUEUE";
for(const k of ["config","guard","input_map","selection"])p.fresh[k]=X.core[k].pin;
p.fresh.files=X.core.input_map.data.files;
p.fresh.independent_adapter_peer=X.adapter_peer;
p.source_selection=X.core.selection.pin;
p.unresolved=["Final hosted-control review is bound only in the sole activation; no original source entry or Python/native outcome is claimed yet."];
const planBody=JSON.stringify(p,null,2)+"\n",planPin=H.pin(planBody);
const old="PLAN_PIN="+JSON.stringify(X.old_plan_pin);
if(X.controller.split(old).length!==2)throw Error("Unique controller plan constant required");
const controllerBody=X.controller.replace(old,"PLAN_PIN="+JSON.stringify(planPin)),controllerPin=H.pin(controllerBody);
const oldWorkflow="CONTROLLER_PIN="+JSON.stringify(X.old_controller_pin);
if(X.workflow.split(oldWorkflow).length!==2)throw Error("Unique workflow controller constant required");
const workflowBody=X.workflow.replace(oldWorkflow,"CONTROLLER_PIN="+JSON.stringify(controllerPin));
return{plan:{body:planBody,pin:planPin,data:p},controller:{body:controllerBody,pin:controllerPin},workflow:{body:workflowBody,pin:H.pin(workflowBody)}};
};
