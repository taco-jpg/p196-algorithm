function(I,H){
 const file=body=>({body,pin:H.pin(body)}),json=x=>file(JSON.stringify(x,null,2)+"\n"),F={...I.base};
 F.Preflight=I.repair.Preflight;
 const p=JSON.parse(I.repair.HostedPlan.body);p.status="ROOT_FROZEN_HOSTED1902D4_COPIED_PROVIDER";p.execution.authorized=true;F.HostedPlan=json(p);
 const oldP="PLAN_PIN="+JSON.stringify(I.repair.HostedPlan.pin);if(I.repair.Controller.body.split(oldP).length!==2)throw Error("plan pin cardinality");
 F.Controller=file(I.repair.Controller.body.replace(oldP,"PLAN_PIN="+JSON.stringify(F.HostedPlan.pin)));
 const oldC="CONTROLLER_PIN="+JSON.stringify(I.repair.Controller.pin);if(I.repair.Workflow.body.split(oldC).length!==2)throw Error("controller pin cardinality");
 F.Workflow=file(I.repair.Workflow.body.replace(oldC,"CONTROLLER_PIN="+JSON.stringify(F.Controller.pin)));
 const a=JSON.parse(I.repair.ActivationTemplate.body);a.plan=F.HostedPlan.pin;a.controller=F.Controller.pin;a.workflow=F.Workflow.pin;F.ActivationTemplate=json(a);
 const s=JSON.parse(I.repair.StageContract.body);s.status="ROOT_FROZEN_DISTINCT_REPAIR1_REVIEW_BEFORE_ACTIVATION";s.activation_rule.sole_child_delta[0].path=s.packet_path+"/ACTIVATE.json";s.activation_template=F.ActivationTemplate.pin;
 const changes={[I.repair.HostedPlan.pin.git_blob]:F.HostedPlan.pin,[I.repair.Controller.pin.git_blob]:F.Controller.pin,[I.repair.Workflow.pin.git_blob]:F.Workflow.pin};for(const r of s.stage_files)if(changes[r.pin.git_blob])r.pin=changes[r.pin.git_blob];
 F.StageContract=json(s);return F;
}