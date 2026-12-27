function correctCurrentWorkflowConcurrency(s,H){
 const out=JSON.parse(JSON.stringify(s)),oldWorkflow=s.files["workflow.yml.draft"],oldPlan=s.files["plan.json"],oldCoord=s.files["run_first_compile.py"];
 const from="  group: research-41ada-rolling-pair-residue-memory-0001-elaboration-repair1-compile";
 const to="  group: research-41ada-rolling-pair-residue-memory32-0001-first-compile";
 if(oldWorkflow.raw.split(from).length!==2)throw Error("Unique old concurrency group");
 const workflow=oldWorkflow.raw.replace(from,to);
 if(workflow.replace(to,from)!==oldWorkflow.raw)throw Error("Workflow inverse");
 out.files["workflow.yml.draft"]={raw:workflow,pin:H.pinText(workflow)};
 out.objects["plan.json"].workflow_sha256=out.files["workflow.yml.draft"].pin.sha256;
 const plan=JSON.stringify(out.objects["plan.json"],null,2)+"\n";out.files["plan.json"]={raw:plan,pin:H.pinText(plan)};
 const cfrom="PLAN_SHA = '"+oldPlan.pin.sha256+"'",cto="PLAN_SHA = '"+out.files["plan.json"].pin.sha256+"'";
 if(oldCoord.raw.split(cfrom).length!==2)throw Error("Unique coordinator plan");
 const coord=oldCoord.raw.replace(cfrom,cto);if(coord.replace(cto,cfrom)!==oldCoord.raw)throw Error("Coordinator inverse");
 out.files["run_first_compile.py"]={raw:coord,pin:H.pinText(coord)};
 for(const [key,path] of [["workflow_sha256","workflow.yml.draft"],["plan_sha256","plan.json"],["coordinator_sha256","run_first_compile.py"]]){
  out.required_operations_fields[key]=out.files[path].pin.sha256;
  for(const meta of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]){out.objects[meta].bindings.find(x=>x.field===key).identity=JSON.parse(JSON.stringify(out.files[path].pin));}
 }
 out.required_decoder_fields.plan_sha256=out.files["plan.json"].pin.sha256;
 for(const meta of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]){const raw=JSON.stringify(out.objects[meta],null,2)+"\n";out.files[meta]={raw,pin:H.pinText(raw)}}
 out.workflow_concurrency_correction={schema:"p196.structural32.unpublished_workflow_concurrency_correction.v1",status:"SOURCE_ONLY_NARROW_CORRECTION",reason:"A retained donor concurrency key named Generic16 despite the new distinct Structural32 branch. Bind the current workflow's own key while preserving cancel-in-progress:false and all source/resource behavior.",program_edits:[{path:"workflow.yml.draft",before:oldWorkflow.pin,after:out.files["workflow.yml.draft"].pin,from,to,operations:1,substitutions:1,exact_inverse:true},{path:"run_first_compile.py",before:oldCoord.pin,after:out.files["run_first_compile.py"].pin,from:cfrom,to:cto,operations:1,substitutions:1,exact_inverse:true}],plan_edit:{before:oldPlan.pin,after:out.files["plan.json"].pin,field:"workflow_sha256",from:oldWorkflow.pin.sha256,to:out.files["workflow.yml.draft"].pin.sha256},subject_evaluations:0,old_successful_checks_replayed:0};
 return out;
}