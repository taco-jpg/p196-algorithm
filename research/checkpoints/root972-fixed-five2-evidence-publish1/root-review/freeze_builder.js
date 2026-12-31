return function freeze(O,H){
 const p=JSON.parse(O.plan.body);if(p.execution_authorized!==false)throw Error("not disabled");
 p.status="ROOT_SELECTED_ORIGINAL_FIXED_FIVE_EVIDENCE";p.execution_authorized=true;
 const pb=JSON.stringify(p,null,2)+"\n",plan={body:pb,pin:H.pin(pb)};
 const before=O.controller.body.split("\n").find(x=>x.startsWith("PLAN_PIN=")),after="PLAN_PIN=json.loads("+JSON.stringify(JSON.stringify(plan.pin))+")";
 if(!before||O.controller.body.split(before).length!==2)throw Error("plan anchor");
 const cb=O.controller.body.replace(before,after),controller={body:cb,pin:H.pin(cb)};
 const wl=O.workflow.body.split("\n").find(x=>x.trimStart().startsWith("EXPECTED=")),newWl=wl.slice(0,wl.indexOf("EXPECTED="))+"EXPECTED="+JSON.stringify(controller.pin);
 const oldArg="run: python3 -B publish_original_blobs.py "+O.controller.pin.git_blob,newArg="run: python3 -B publish_original_blobs.py "+controller.pin.git_blob;
 if(O.workflow.body.split(wl).length!==2||O.workflow.body.split(oldArg).length!==2)throw Error("workflow anchor");
 const wb=O.workflow.body.replace(wl,newWl).replace(oldArg,newArg),workflow={body:wb,pin:H.pin(wb)};
 return {plan,controller,workflow,edits:{controller:[{before,after}],workflow:[{before:wl,after:newWl},{before:oldArg,after:newArg}]}};
};
