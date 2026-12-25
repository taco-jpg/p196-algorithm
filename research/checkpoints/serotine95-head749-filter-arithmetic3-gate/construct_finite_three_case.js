function buildFiniteThreeCase(baseController,baseWorkflow,baseScope,baseProject,rows,U,G) {
 const need=(c,m)=>{if(!c)throw Error(m);};
 const json=v=>JSON.stringify(v,null,2)+"\n";
 const canonical=v=>JSON.stringify((function sort(x){return Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;})(v));
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 need(rows.length===3 && rows.map(x=>x.n).join(",")==="34,26,19","fixed finite order");
 need(rows.every(x=>x.target.original_source_review!==null),"genuine reviews pending");
 const targets=rows.map(x=>x.target),modules=targets.map(x=>x.module),endpoints=targets.flatMap(x=>x.endpoints);
 need(endpoints.length===3 && targets.every(x=>x.imports.length===1&&x.imports[0]==="Std"),"Std-only targets");
 const descriptor=U.sha256(U.utf8encode(canonical(targets)));
 const scope=JSON.parse(JSON.stringify(baseScope));
 Object.assign(scope,{schema:"p196-r95-finite-survivors-fixed-three-three-scope-v1",status:"UNFROZEN",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets,new_module_count:3,new_endpoint_count:3,new_native_stages:9});
 const project=JSON.parse(JSON.stringify(baseProject)),old=project.old_modules.map(x=>x.module);
 Object.assign(project,{new_module_count:3,new_endpoint_count:3,new_native_stages:9,new_modules:targets.map(t=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,t[k]]))),project_order:[...old,...modules],project_edges:Object.fromEntries([...old.map(m=>[m,project.project_edges[m]]),...modules.map(m=>[m,[]])]),retained_unused_context_modules:old,retained_context_reason:"Preserve the exact reviewed seven-input restoration contract without any old build or replay. All three new finite modules import Std only; the original runtime supplies its pinned Std object. None imports or schedules the accepted Head749 scalar module."});
 const inventory={schema:"p196-r95-head749-filter-arithmetic-full-type-inventory-v1",status:"ORIGINAL_AUDITS_UNCHANGED_NATIVE_PENDING",types:rows.map(r=>({module:r.target.module,name:r.target.endpoints[0].split(".").at(-1),endpoint:r.target.endpoints[0],full_public_type:r.public[r.target.endpoints[0]],full_expanded_type:r.expanded[r.target.endpoints[0]],full_type_utf8_bytes:r.full_type_bytes,byte_exact_full_type_match:true})),endpoint_count:3,source_edits:0,audit_edits:0};
 const projectText=json(project),inventoryText=json(inventory),pp=pin(projectText),ip=pin(inventoryText);
 let controller=baseController;const patches=[];
 function replace(oldText,newText,label) {
  const at=controller.indexOf(oldText);need(at>=0&&controller.indexOf(oldText,at+1)<0,"ambiguous/missing patch "+label);
  patches.push({label,sequential_offset:at,sequential_utf8_offset:U.utf8encode(controller.slice(0,at)).length,old:oldText,new:newText});
  controller=controller.slice(0,at)+newText+controller.slice(at+oldText.length);
 }
 const oldModules=baseScope.targets.map(x=>x.module),oldEndpoints=baseScope.targets.flatMap(x=>x.endpoints);
 const pyList=(name,xs)=>name+"=[\n"+xs.map(x=>" "+JSON.stringify(x)).join(",\n")+"\n]";
 replace('"""Inactive fixed gate: Head749 scalar filter and finite34 filter; two modules/three endpoints."""','"""Inactive fixed gate: finite survivor34, survivor26 and survivor19; three modules/three endpoints."""',"finite-only case description");
 replace(pyList("EXPECTED_MODULES",oldModules),pyList("EXPECTED_MODULES",modules),"fixed three finite modules");
 replace(pyList("EXPECTED_ENDPOINTS",oldEndpoints),pyList("EXPECTED_ENDPOINTS",endpoints),"fixed three finite endpoints");
 const previousDescriptor=U.sha256(U.utf8encode(canonical(baseScope.targets)));
 replace('TARGET_DESCRIPTOR_SHA="'+previousDescriptor+'"','TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"exact target descriptor");
 function inputPin(name,prior,next){replace(' "'+name+'": {\n  "bytes": '+prior.bytes+',\n  "sha256": "'+prior.sha256+'"\n }',' "'+name+'": {\n  "bytes": '+next.bytes+',\n  "sha256": "'+next.sha256+'"\n }',"pin "+name);}
 inputPin("PROJECT_CLOSURE.json",pin(json(baseProject)),pp);
 const oldFull=/ "FULL_TYPE_INVENTORY.json": \{\n  "bytes": (\d+),\n  "sha256": "([0-9a-f]+)"\n \}/.exec(controller);need(oldFull,"old type inventory pin");
 inputPin("FULL_TYPE_INVENTORY.json",{bytes:Number(oldFull[1]),sha256:oldFull[2]},ip);
 replace(' "reviews/Scalar.COMBINED_REVIEW.json",\n "reviews/Finite34.COMBINED_REVIEW.json",',' "reviews/Finite34.COMBINED_REVIEW.json",\n "reviews/Finite26.COMBINED_REVIEW.json",\n "reviews/Finite19.COMBINED_REVIEW.json",',"current review evidence files");
 replace(' "CONTROL_DELTA.json",',' "FINITE_ONLY_CONTROL_DELTA.json",',"current control delta evidence");
 replace(' "FUNCTION_BINDINGS.json",',' "FINITE_ONLY_FUNCTION_BINDINGS.json",',"current function evidence");
 replace(' "STATIC_COMPATIBILITY.json",',' "FINITE_ONLY_STATIC_CHECKS.json",',"current static evidence");
 replace(' "reviews/Scalar.COMBINED_REVIEW.json",\n "reviews/Finite34.COMBINED_REVIEW.json")',' "reviews/Finite34.COMBINED_REVIEW.json",\n "reviews/Finite26.COMBINED_REVIEW.json",\n "reviews/Finite19.COMBINED_REVIEW.json")',"current executable review files");
 replace('scope["schema"]=="p196-r95-head749-filter-arithmetic-fixed-two-three-scope-v1"','scope["schema"]=="p196-r95-finite-survivors-fixed-three-three-scope-v1"',"fixed three-three scope identifier");
 replace('scope["new_module_count"]==2','scope["new_module_count"]==3',"scope module count");
 replace('scope["new_native_stages"]==6','scope["new_native_stages"]==9',"scope stage count");
 replace('"BLOCKED: fixed Head749 scalar/finite34 arithmetic scope is not frozen"','"BLOCKED: fixed finite34/26/19 scope is not frozen"',"unfrozen case message");
 replace('review["new_module_count"]==2','review["new_module_count"]==3',"authentic control-review module count");
 replace('review["new_native_stages"]==6','review["new_native_stages"]==9',"authentic control-review stage count");
 replace('project["new_module_count"]==2','project["new_module_count"]==3',"project module count");
 replace('project["new_native_stages"]==6','project["new_native_stages"]==9',"project stage count");
 replace('assert index in (0,1)','assert index in (0,1,2)',"third generic source-review index");
 replace('assert len(self.receipts)==6 and len(self.accepted)==2','assert len(self.receipts)==9 and len(self.accepted)==3',"native complete receipt/module count");
 replace('"strict_compilations":2,"official_same_object_replays":2,"native_processes":6,','"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,',"truthful final three-three-nine receipt");
 replace('for index in range(1,3):','for index in range(1,4):',"collect all three original imported audits");
 let workflow=baseWorkflow;const workflowPatches=[];
 function wf(oldText,newText,label){const at=workflow.indexOf(oldText);need(at>=0&&workflow.indexOf(oldText,at+1)<0,"workflow patch "+label);workflowPatches.push({label,sequential_offset:at,sequential_utf8_offset:U.utf8encode(workflow.slice(0,at)).length,old:oldText,new:newText});workflow=workflow.slice(0,at)+newText+workflow.slice(at+oldText.length);}
 wf("name: Verify Serotine95 Head749 scalar and finite34 arithmetic standalone","name: Verify Serotine95 finite survivor34, survivor26 and survivor19 standalone","workflow case title");
 wf("Check two unchanged modules, three endpoints, original reviews and exact old receipts","Check three unchanged finite modules, three endpoints, original reviews and exact old receipts","preflight label");
 wf("Two strict compiles, two official same-object replays, and three expanded type audits","Three strict compiles, three official same-object replays, and three expanded type audits","native label");
 function inverse(after,ps){let s=after;for(const p of [...ps].reverse()){need(s.slice(p.sequential_offset,p.sequential_offset+p.new.length)===p.new,"inverse patch");s=s.slice(0,p.sequential_offset)+p.old+s.slice(p.sequential_offset+p.new.length);}return s;}
 need(inverse(controller,patches)===baseController,"whole controller inverse");
 need(inverse(workflow,workflowPatches)===baseWorkflow,"whole workflow inverse");
 need(!controller.includes("OuterSevenFourNineFifthPredecessorArithmetic")&&!controller.includes("reviews/Scalar.COMBINED_REVIEW.json"),"accepted scalar must be absent");
 return {scope,project,projectText,inventory,inventoryText,controller,workflow,descriptor,patches,workflowPatches,pins:{controller:pin(controller),workflow:pin(workflow),project:pp,inventory:ip},source_review_schema_changed:false,control_review_schema_changed:false};
}
