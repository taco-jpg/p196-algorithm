function buildWidth19Controls(cfg,r,m,U,G){
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 let controller=r.baseline_controller.content,workflow=r.baseline_workflow.content;
 const controllerPatches=[],workflowPatches=[];
 const change=(kind,id,before,after)=>{
   let t=kind==="controller"?controller:workflow;
   const i=t.indexOf(before); if(i<0||t.indexOf(before,i+1)>=0)throw Error("nonunique "+kind+" "+id);
   const p={id,offset:U.utf8encode(t.slice(0,i)).length,before,after};
   t=t.slice(0,i)+after+t.slice(i+before.length);
   if(kind==="controller"){controller=t;controllerPatches.push(p);}else{workflow=t;workflowPatches.push(p);}
 };
 const c=(id,a,b)=>change("controller",id,a,b),w=(id,a,b)=>change("workflow",id,a,b);
 const block=(name,end)=>{const s=controller.indexOf(name+"="),e=controller.indexOf(end,s);if(s<0||e<0)throw Error(name);return controller.slice(s,e);};
 c("description",'"""Inactive fixed gate: extended lower34, weak interface and finite4; three modules/four endpoints."""','"""Inactive fixed gate: width19 terminal exclusion; one module/two endpoints."""');
 c("isolated_activation_branch",'BRANCH="research/serotine95-mixed-prefix-20261224"','BRANCH="'+cfg.activation_branch+'"');
 c("exact_modules",block("EXPECTED_MODULES","\nEXPECTED_ENDPOINTS="),"EXPECTED_MODULES=[\n "+m.modules.map(x=>JSON.stringify(x)).join(",\n ")+"\n]");
 c("exact_endpoints",block("EXPECTED_ENDPOINTS","\nEXPECTED_OLD_MODULES="),"EXPECTED_ENDPOINTS=[\n "+m.endpoints.map(x=>JSON.stringify(x)).join(",\n ")+"\n]");
 c("target_descriptor",controller.match(/^TARGET_DESCRIPTOR_SHA="[^"]+"$/m)[0],'TARGET_DESCRIPTOR_SHA="'+m.descriptor+'"');
 const oldPins=JSON.parse(block("INPUT_PINS","\nCONTROL_PATHS=").slice("INPUT_PINS=".length)),newPins=JSON.parse(JSON.stringify(oldPins));
 for(const[name,k]of[["PROJECT_CLOSURE.json","project"],["FULL_TYPE_INVENTORY.json","types"]])newPins[name]={bytes:m.pins[k].bytes,sha256:m.pins[k].sha256};
 c("input_metadata_pins",block("INPUT_PINS","\nCONTROL_PATHS="),"INPUT_PINS="+JSON.stringify(newPins,null,1));
 const oldControl=JSON.parse(block("CONTROL_FILES","\nEXECUTABLE_INPUT_FILES=").slice("CONTROL_FILES=".length));
 const controls=oldControl.filter(x=>!x.startsWith("reviews/")).map(x=>x.replace("HEAD34_FINITE4_","WIDTH19_"));
 const at=controls.indexOf("WIDTH19_CONTROL_DELTA.json");controls.splice(at,0,"reviews/Width19.COMBINED_REVIEW.json");
 c("selected_evidence_control_files",block("CONTROL_FILES","\nEXECUTABLE_INPUT_FILES="),"CONTROL_FILES="+JSON.stringify(controls,null,1));
 const oldExec=block("EXECUTABLE_INPUT_FILES","\nFREEZE_FIELDS=");
 const execNames=[...oldExec.matchAll(/"([^"]+)"/g)].map(x=>x[1]).filter(x=>!x.startsWith("reviews/"));
 execNames.push("reviews/Width19.COMBINED_REVIEW.json");
 c("frozen_executable_inputs",oldExec,"EXECUTABLE_INPUT_FILES=(\n "+execNames.map(x=>JSON.stringify(x)).join(",\n ")+")");
 c("scope_schema",'assert scope["schema"]=="p196-r95-head34-lower-weak-finite4-fixed-three-four-scope-v1"','assert scope["schema"]=="'+cfg.scope_schema+'"');
 c("scope_counts",'assert scope["new_module_count"]==3 and scope["new_endpoint_count"]==4\n    assert scope["old_module_count"]==7 and scope["new_native_stages"]==9','assert scope["new_module_count"]==1 and scope["new_endpoint_count"]==2\n    assert scope["old_module_count"]==7 and scope["new_native_stages"]==3');
 c("unfrozen_label","BLOCKED: fixed lower34/weak/finite4 scope is not frozen","BLOCKED: fixed width19 terminal scope is not frozen");
 c("control_review_counts",'assert review["new_module_count"]==3 and review["new_endpoint_count"]==4\n    assert review["old_module_count"]==7 and review["new_native_stages"]==9','assert review["new_module_count"]==1 and review["new_endpoint_count"]==2\n    assert review["old_module_count"]==7 and review["new_native_stages"]==3');
 c("project_schema",'assert project["schema"]=="p196-r95-head34-lower-weak-finite4-project-closure-v1"','assert project["schema"]=="'+cfg.project_schema+'"');
 c("project_counts",'assert project["old_module_count"]==7 and project["new_module_count"]==3\n    assert project["new_endpoint_count"]==4 and project["new_native_stages"]==9','assert project["old_module_count"]==7 and project["new_module_count"]==1\n    assert project["new_endpoint_count"]==2 and project["new_native_stages"]==3');
 c("sole_source_review_index","assert index in (0,1,2)","assert index == 0");
 c("completed_stage_counts","assert len(self.receipts)==9 and len(self.accepted)==3","assert len(self.receipts)==3 and len(self.accepted)==1");
 c("accepted_endpoint_counts",'"modules":self.accepted,"endpoint_count":4,"explicit_imported_types":4,','"modules":self.accepted,"endpoint_count":2,"explicit_imported_types":2,');
 c("accepted_native_counts",'"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,','"strict_compilations":1,"official_same_object_replays":1,"native_processes":3,');
 c("single_audit_collection","for index in range(1,4):","for index in range(1,2):");
 w("workflow_label","name: Verify Serotine95 extended lower34, weak interface and finite4 standalone","name: Verify Serotine95 width19 terminal exclusion standalone");
 w("isolated_branch","branches: [research/serotine95-mixed-prefix-20261224]","branches: ["+cfg.activation_branch+"]");
 w("bounded_checkout_depth","fetch-depth: 0","fetch-depth: 2");
 w("preflight_label","Check three unchanged modules, four endpoints, original reviews and exact old receipts","Check one unchanged module, two endpoints, original review and exact old receipts");
 w("native_label","Three strict compiles, three official same-object replays, and three expanded type audits","One strict compile, one official same-object replay, and one expanded type audit");
 const apply=(t,ps,inv)=>{for(const p of inv?[...ps].reverse():ps){const a=inv?p.after:p.before,b=inv?p.before:p.after,bytes=U.utf8encode(t),n=U.utf8encode(a).length;if(U.utf8decode(bytes.slice(p.offset,p.offset+n))!==a)throw Error("inverse "+p.id);t=U.utf8decode(bytes.slice(0,p.offset))+b+U.utf8decode(bytes.slice(p.offset+n));}return t;};
 for(const[k,ps]of[["controller",controllerPatches],["workflow",workflowPatches]]){const old=r["baseline_"+k].content,now=k==="controller"?controller:workflow;if(apply(old,ps,false)!==now||apply(now,ps,true)!==old)throw Error(k+" full inverse");}
 return{controller,workflow,controllerPatches,workflowPatches,controls,execNames,inputPins:newPins,pins:{controller:pin(controller),workflow:pin(workflow)}};
}
