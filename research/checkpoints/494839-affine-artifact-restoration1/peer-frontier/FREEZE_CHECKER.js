function checkAffineFreeze(base, frozen, inverse, H, interfaceDoc) {
 const checks=[];const eq=(id,a,b)=>checks.push({id,pass:H.equal(a,b)});
 const pin=x=>H.textPin(x);
 eq("interface_identity",inverse.interface,pin(base.interface));
 eq("allowed_five_fields",inverse.allowed_fields,interfaceDoc.root_freeze_fields);
 eq("file_count",inverse.files.length,3);
 const keyByName={"AUTHORITY.json":"authority","CONTROLLER.py":"controller",
 ".github/workflows/research-494839-affine-artifact-restoration1-once.yml":"workflow"};
 for(const f of inverse.files){
  const k=keyByName[f.name];
  eq("before_identity_"+k,pin(f.before_utf8),f.before_pin);
  eq("after_identity_"+k,pin(f.after_utf8),f.after_pin);
  eq("base_full_bytes_"+k,f.before_utf8,base[k]);
  eq("frozen_full_bytes_"+k,f.after_utf8,frozen[k]);
 }
 const oldA=JSON.parse(base.authority),newA=JSON.parse(frozen.authority);
 const expectedA=JSON.parse(base.authority);
 expectedA.status="ROOT_FROZEN_AFFINE_ARTIFACT_RESTORATION";expectedA.execution_authorized=true;
 eq("authority_exact_two_fields",frozen.authority,JSON.stringify(expectedA,null,2)+"\n");
 const backA=JSON.parse(frozen.authority);backA.status=oldA.status;backA.execution_authorized=oldA.execution_authorized;
 eq("authority_complete_reverse",JSON.stringify(backA,null,2)+"\n",base.authority);
 const replaceConstant=(raw,name,value)=>raw.replace(new RegExp("^(\\s*"+name+"=).+$","m"),(_,prefix)=>prefix+JSON.stringify(value));
 let forwardC=replaceConstant(base.controller,"PLAN_STATUS",newA.status);
 forwardC=replaceConstant(forwardC,"AUTHORITY_PIN",pin(frozen.authority));
 eq("controller_exact_two_fields",forwardC,frozen.controller);
 let backC=replaceConstant(frozen.controller,"PLAN_STATUS",oldA.status);
 backC=replaceConstant(backC,"AUTHORITY_PIN",pin(base.authority));
 eq("controller_complete_reverse",backC,base.controller);
 eq("workflow_exact_one_field",replaceConstant(base.workflow,"CONTROLLER_PIN",pin(frozen.controller)),frozen.workflow);
 eq("workflow_complete_reverse",replaceConstant(frozen.workflow,"CONTROLLER_PIN",pin(base.controller)),base.workflow);
 eq("manifest_unchanged",inverse.manifest_unchanged,oldA.manifest);
 eq("selection_unchanged",inverse.selection_unchanged,oldA.selection);
 eq("source_changes_zero",inverse.mathematical_source_changes,0);
 eq("native_invocations_zero",inverse.original_native_invocations,0);
 eq("root_stage_not_yet_selected",inverse.stage_commit,null);
 eq("root_activation_not_yet_selected",inverse.activation_commit,null);
 eq("root_authorized_status",newA.status,"ROOT_FROZEN_AFFINE_ARTIFACT_RESTORATION");
 eq("root_authorized_bool",newA.execution_authorized,true);
 eq("uppercase_stage_path_preserved",frozen.controller.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'),true);
 eq("matching_activation_read",frozen.controller.includes('/"affine-artifact-restoration1-ACTIVATE.json"'),true);
 eq("matching_activation_write",frozen.workflow.includes('root/"affine-artifact-restoration1-ACTIVATE.json"'),true);
 eq("fixed_artifact_upload",frozen.workflow.includes('path: \u0024{{ runner.temp }}/p196-affine-artifact-restoration1-\u0024{{ github.run_id }}/'),true);
 eq("request_contract_unchanged",newA.archive,oldA.archive);
 eq("same_source_identity",newA.source_identity,oldA.source_identity);
 eq("same_audit_identity",newA.fresh_artifact_audit_driver,oldA.fresh_artifact_audit_driver);
 return {schema:"P196_AFFINE_ARTIFACT_RESTORATION_FREEZE_PEER_CHECKS_V1",
 comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
