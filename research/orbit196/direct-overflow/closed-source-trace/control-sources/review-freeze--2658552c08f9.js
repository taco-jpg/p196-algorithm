function(I,H){
 const file=body=>({body,pin:H.pin(body)}),json=x=>file(JSON.stringify(x,null,2)+"\n"),clone=x=>JSON.parse(JSON.stringify(x));
 const F={Adapter:file(I.newAdapter),Preflight:file(I.newTests),Finalizer:file(I.baseFinalizer),CurrentPlan:file(I.newMathPlan),PeerBinding:file(I.newSourcePeer),TargetSpec:file(I.newTarget)};
 const g=JSON.parse(I.newGuard);g.status="ROOT_FROZEN_ONE_NATIVE_ENTRY";g.execution_authorized=true;F.Guard=json(g);
 const c=JSON.parse(I.newConfig);c.status="ROOT_FROZEN_COPIED_PROVIDER_SINGLETON";c.execution_authorized=true;c.fresh_authority.pin=F.Guard.pin;F.Config=json(c);
 const m=JSON.parse(I.newMap);m.status="ROOT_FROZEN_TRACE_COMPLETE113_INPUT_MAP";const changes={};
 changes[H.pin(I.newGuard).git_blob]=F.Guard.pin;changes[H.pin(I.newConfig).git_blob]=F.Config.pin;
 for(const r of m.files)if(changes[r.pin.git_blob])r.pin=changes[r.pin.git_blob];F.InputMap=json(m);
 const p=JSON.parse(I.newPlan);p.status="ROOT_FROZEN_HOSTEDE44680_COPIED_PROVIDER";p.execution.authorized=true;p.fresh.status="ROOT_SELECTED_TRACE_COPIED_PROVIDER";
 p.fresh.config=F.Config.pin;p.fresh.guard=F.Guard.pin;p.fresh.input_map=F.InputMap.pin;p.fresh.files=clone(m.files);F.HostedPlan=json(p);
 if(I.newController.split("PLAN_PIN=None").length!==2)throw Error("controller disabled pin count");
 F.Controller=file(I.newController.replace("PLAN_PIN=None","PLAN_PIN="+JSON.stringify(F.HostedPlan.pin)));
 if(I.newWorkflow.split("CONTROLLER_PIN=None").length!==2)throw Error("workflow disabled pin count");
 F.Workflow=file(I.newWorkflow.replace("CONTROLLER_PIN=None","CONTROLLER_PIN="+JSON.stringify(F.Controller.pin)));
 const base="research/checkpoints/root972-hostede44680-once",rows=[
 {path:base+"/CONTROLLER.py",pin:F.Controller.pin,mode:"100644"},
 {path:base+"/PLAN.json",pin:F.HostedPlan.pin,mode:"100644"},
 {path:base+"/PREFLIGHT.py",pin:F.Preflight.pin,mode:"100644"},
 {path:base+"/PREFLIGHT_ORIGINAL.py",pin:p.preflight.original_pin,mode:"100644"},
 {path:base+"/TRANSPORT_ORIGINAL.py",pin:p.original.transport_controller,mode:"100644"},
 {path:base+"/ENVELOPE_ORIGINAL.py",pin:p.original_envelope,mode:"100644"},
 {path:".github/workflows/research-root972-hostede44680-once.yml",pin:F.Workflow.pin,mode:"100644"},
 ...m.files.map(r=>({path:base+"/files/"+r.path,pin:r.pin,mode:"100644"}))];
 F.StageContract=json({schema:"p196.trace-root-frozen-stage-contract.v1",status:"ROOT_FROZEN_DISTINCT_REVIEW_BEFORE_ACTIVATION",stage_files:rows,activation_path:base+"/ACTIVATE.json",qualification:"Exactly seven envelope/workflow files and113 immutable input rows. Distinct frozen control review must be present before the separate sole activation."});
 return F;
}
