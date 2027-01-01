function reviewGuard28Freeze(x,H){
const rows=[],eq=(label,a,b)=>rows.push({label,pass:H.equal(a,b)}),v=JSON.parse(x.inverseRaw),d=JSON.parse(x.interfaceRaw);
eq("inverse:identity",H.textPin(x.inverseRaw),x.pins.inverse);
eq("inverse:interface",v.interface,x.pins.interface);
eq("inverse:exact_five_fields",v.allowed_fields,d.root_freeze_fields);
eq("inverse:three_complete_files",v.files.length,3);
const current={authority:x.authorityRaw,controller:x.controllerRaw,workflow:x.workflowRaw},frozen={authority:x.frozenAuthorityRaw,controller:x.frozenControllerRaw,workflow:x.frozenWorkflowRaw};
for(const f of v.files){
eq(f.role+":before_text",f.before_utf8,current[f.role]);eq(f.role+":after_text",f.after_utf8,frozen[f.role]);
eq(f.role+":before_identity",H.textPin(f.before_utf8),f.before);eq(f.role+":after_identity",H.textPin(f.after_utf8),f.after);
eq(f.role+":before_authority",f.before,d.primary[f.role]);eq(f.role+":after_remote_pin",f.after,x.pins["frozen_"+f.role]);
}
const old=JSON.parse(x.authorityRaw),now=JSON.parse(x.frozenAuthorityRaw),want={...old,status:"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE",execution_authorized:true};
eq("authority:only_two_fields",now,want);
eq("authority:exact_serialization",x.frozenAuthorityRaw,JSON.stringify(want,null,2)+"\n");
const authLine="AUTHORITY_PIN="+JSON.stringify(x.pins.frozen_authority);
const oldAuthLine="AUTHORITY_PIN="+JSON.stringify(d.primary.authority);
const wantController=x.controllerRaw.replace('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace(oldAuthLine,authLine);
eq("controller:only_two_constants",x.frozenControllerRaw,wantController);
const wantWorkflow=x.workflowRaw.replace("CONTROLLER_PIN="+JSON.stringify(d.primary.controller),"CONTROLLER_PIN="+JSON.stringify(x.pins.frozen_controller));
eq("workflow:only_controller_pin",x.frozenWorkflowRaw,wantWorkflow);
const revA={...now,status:old.status,execution_authorized:old.execution_authorized};
eq("reverse:authority",JSON.stringify(revA,null,2)+"\n",x.authorityRaw);
eq("reverse:controller",x.frozenControllerRaw.replace('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"').replace(authLine,oldAuthLine),x.controllerRaw);
eq("reverse:workflow",x.frozenWorkflowRaw.replace("CONTROLLER_PIN="+JSON.stringify(x.pins.frozen_controller),"CONTROLLER_PIN="+JSON.stringify(d.primary.controller)),x.workflowRaw);
eq("unchanged:manifest",v.manifest_unchanged,d.primary.manifest);eq("unchanged:selection",v.selection_unchanged,d.primary.selection);eq("unchanged:source_driver",v.source_driver_changes,0);eq("unchanged:native",v.native_invocations,0);
eq("frozen:temp28_read",x.frozenControllerRaw.includes('Path(os.environ["RUNNER_TEMP"])/"original-guard28-ACTIVATE.json"'),true);
eq("frozen:temp28_write",x.frozenWorkflowRaw.includes('(root/"original-guard28-ACTIVATE.json").write_bytes(activation_raw)'),true);
eq("frozen:uppercase_stage",x.frozenControllerRaw.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'),true);
eq("frozen:authority_task",now.task,"root494839-original-guard28");
eq("frozen:one_attempt",now.run_attempt,1);eq("frozen:one_workflow",now.workflow_run_number,1);
return{schema:"P196_GUARD28_BOUNDED_FREEZE_DISTINCT_CHECKS_V1",count:rows.length,failures:rows.filter(r=>!r.pass),rows,execution:{controller:0,workflow:0,native:0,provider:0,source:0,type:0,endpoint:0,archive:0,ref:0}};
}
