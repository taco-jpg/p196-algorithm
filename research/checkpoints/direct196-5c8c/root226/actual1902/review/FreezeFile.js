function(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),file=body=>({body,pin:H.pin(body)}),json=x=>file(JSON.stringify(x,null,2)+"\n");
 const old=I.files,F={Adapter:old.Adapter,Preflight:old.Preflight,Finalizer:old.Finalizer,CurrentPlan:old.CurrentPlan,PeerBinding:old.PeerBinding,TargetSpec:old.TargetSpec};
 const g=JSON.parse(old.Guard.body);g.status="ROOT_FROZEN_ONE_NATIVE_ENTRY";g.execution_authorized=true;F.Guard=json(g);
 const c=JSON.parse(old.Config.body);c.status="ROOT_FROZEN_COPIED_PROVIDER_SINGLETON";c.execution_authorized=true;c.fresh_authority.pin=F.Guard.pin;F.Config=json(c);
 const m=JSON.parse(old.InputMap.body);m.status="ROOT_FROZEN_ACTUAL_HIGH_BLOCK_COMPLETE131_INPUT_MAP";
 const changes={};changes[old.Guard.pin.git_blob]=F.Guard.pin;changes[old.Config.pin.git_blob]=F.Config.pin;
 for(const r of m.files)if(changes[r.pin.git_blob])r.pin=changes[r.pin.git_blob];F.InputMap=json(m);
 const p=JSON.parse(old.HostedPlan.body);p.status="ROOT_FROZEN_HOSTED1902D4_COPIED_PROVIDER";p.execution.authorized=true;p.fresh.status="ROOT_SELECTED_ACTUAL_HIGH_BLOCK_COPIED_PROVIDER";
 p.fresh.config=F.Config.pin;p.fresh.guard=F.Guard.pin;p.fresh.input_map=F.InputMap.pin;p.fresh.files=clone(m.files);F.HostedPlan=json(p);
 const oldLine="PLAN_PIN="+JSON.stringify(old.HostedPlan.pin),newLine="PLAN_PIN="+JSON.stringify(F.HostedPlan.pin);
 if(old.Controller.body.split(oldLine).length!==2)throw Error("controller plan pin count");
 F.Controller=file(old.Controller.body.replace(oldLine,newLine));
 const oldCP="CONTROLLER_PIN="+JSON.stringify(old.Controller.pin),newCP="CONTROLLER_PIN="+JSON.stringify(F.Controller.pin);
 if(old.Workflow.body.split(oldCP).length!==2)throw Error("workflow controller pin count");
 F.Workflow=file(old.Workflow.body.replace(oldCP,newCP));
 const s=JSON.parse(old.StageContract.body);s.status="ROOT_FROZEN_DISTINCT_REVIEW_BEFORE_ACTIVATION";
 for(const k of ["Guard","Config","HostedPlan","Controller","Workflow"])changes[old[k].pin.git_blob]=F[k].pin;
 for(const r of s.stage_files)if(changes[r.pin.git_blob])r.pin=changes[r.pin.git_blob];
 F.StageContract=json(s);F.ProviderFunction=old.ProviderFunction;return F;
}
