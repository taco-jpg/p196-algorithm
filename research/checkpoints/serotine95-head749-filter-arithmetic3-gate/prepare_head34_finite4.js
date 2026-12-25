function buildHead34Finite4(x,pin,utf8){
 const clone=z=>JSON.parse(JSON.stringify(z)),sort=z=>Array.isArray(z)?z.map(sort):z&&typeof z==="object"?Object.fromEntries(Object.keys(z).sort().map(k=>[k,sort(z[k])])):z;
 const scope=clone(x.scope);scope.schema="p196-r95-head34-lower-weak-finite4-fixed-three-four-scope-v1";
 scope.status="UNFROZEN";scope.source_commit=null;scope.activation_base=null;scope.root_control_review=null;scope.independent_control_review=null;
 scope.targets=clone(x.targets);scope.new_endpoint_count=4;scope.source_api_review=x.targets.every(t=>t.original_source_review!==null)?"SOURCE_API_PASS_NATIVE_PENDING":"SOURCE_API_REVIEW_PENDING";
 const project=clone(x.project);project.schema="p196-r95-head34-lower-weak-finite4-project-closure-v1";project.status="REVIEWED_SOURCES_NATIVE_PENDING";
 project.new_endpoint_count=4;project.new_modules=x.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(t=>t.module).concat(x.targets.map(t=>t.module));
 project.project_edges=Object.fromEntries(project.old_modules.concat(project.new_modules).map(t=>[t.module,t.imports.filter(n=>n.startsWith("P196."))]));
 project.retained_unused_context_modules=project.old_modules.map(t=>t.module).filter(n=>!["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"].includes(n));
 project.retained_context_reason="The unchanged seven-input accepted context and restoration engine are retained. Only the two foundation/prefix objects are needed by the new lower-bound source; the other five remain explicitly unused original context inputs, with zero native reexecution.";
 project.qualification="Three new modules and four endpoints: extended two-step head34 bounds, its weak API adapter, and the independent Std-only finite4 filter. The adapter imports the earlier newly verified lower-bound object only after all three earlier stages pass. Previously accepted finite/scalar/profile targets are excluded.";
 const inventory={schema:"p196-head34-lower-weak-finite4-full-types-v1",status:x.targets.every(t=>t.original_source_review!==null)?"EXACT_AUTHENTIC_SOURCE_AUDIT_REVIEW_TYPES":"SOURCE_AUDIT_TYPES_REVIEW_BINDING_PENDING",types:x.fullTypes,endpoint_count:4,source_edits:0,audit_edits:0};
 const projectText=JSON.stringify(project,null,2)+"\n",inventoryText=JSON.stringify(inventory,null,2)+"\n";
 const descriptor=pin(JSON.stringify(sort(scope.targets))).sha256;
 let controller=x.controller,workflow=x.workflow;const patches=[],workflowPatches=[];
 const rep=(old,ne,label)=>{const i=controller.indexOf(old);if(i<0||controller.indexOf(old,i+old.length)>=0)throw Error(label);patches.push({label,sequential_offset:i,sequential_offset_utf8:utf8(controller.slice(0,i)).length,old,new:ne});controller=controller.slice(0,i)+ne+controller.slice(i+old.length);};
 const sec=(a,b)=>{const i=controller.indexOf(a),j=controller.indexOf(b,i+a.length);if(i<0||j<0)throw Error(a);return controller.slice(i,j);};
 const wp=(old,ne,label)=>{const i=workflow.indexOf(old);if(i<0||workflow.indexOf(old,i+old.length)>=0)throw Error(label);workflowPatches.push({label,sequential_offset:i,sequential_offset_utf8:utf8(workflow.slice(0,i)).length,old,new:ne});workflow=workflow.slice(0,i)+ne+workflow.slice(i+old.length);};
 rep('"""Inactive fixed gate: finite survivor34, survivor26 and survivor19; three modules/three endpoints."""','"""Inactive fixed gate: extended lower34, weak interface and finite4; three modules/four endpoints."""',"case description");
 rep(sec("EXPECTED_MODULES=[","EXPECTED_ENDPOINTS="),"EXPECTED_MODULES="+JSON.stringify(scope.targets.map(t=>t.module),null,1)+"\n","exact three new modules");
 rep(sec("EXPECTED_ENDPOINTS=[","EXPECTED_OLD_MODULES="),"EXPECTED_ENDPOINTS="+JSON.stringify(scope.targets.flatMap(t=>t.endpoints),null,1)+"\n","exact four new endpoints");
 rep(controller.match(/TARGET_DESCRIPTOR_SHA="[a-f0-9]{64}"/)[0],'TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"exact current descriptor");
 const originalPins=JSON.parse(sec("INPUT_PINS={","\nCONTROL_PATHS=").slice("INPUT_PINS=".length)),pins=clone(originalPins);
 for(const [name,text] of [["PROJECT_CLOSURE.json",projectText],["FULL_TYPE_INVENTORY.json",inventoryText]]){const p=pin(text);pins[name]={bytes:p.bytes,sha256:p.sha256};}
 rep(sec("INPUT_PINS={","\nCONTROL_PATHS="),"INPUT_PINS="+JSON.stringify(pins,null,1),"exact project and full-type pins");
 rep(' "reviews/Finite34.COMBINED_REVIEW.json",\n "reviews/Finite26.COMBINED_REVIEW.json",\n "reviews/Finite19.COMBINED_REVIEW.json",\n "FINITE_ONLY_CONTROL_DELTA.json",\n "FINITE_ONLY_FUNCTION_BINDINGS.json",\n "FINITE_ONLY_STATIC_CHECKS.json",',
 ' "reviews/Head34Lower.COMBINED_REVIEW.json",\n "reviews/Head34Weak.COMBINED_REVIEW.json",\n "reviews/Finite4.COMBINED_REVIEW.json",\n "HEAD34_FINITE4_CONTROL_DELTA.json",\n "HEAD34_FINITE4_FUNCTION_BINDINGS.json",\n "HEAD34_FINITE4_STATIC_CHECKS.json",',"actual source reviews and control evidence");
 rep(' "reviews/Finite34.COMBINED_REVIEW.json",\n "reviews/Finite26.COMBINED_REVIEW.json",\n "reviews/Finite19.COMBINED_REVIEW.json")',
 ' "reviews/Head34Lower.COMBINED_REVIEW.json",\n "reviews/Head34Weak.COMBINED_REVIEW.json",\n "reviews/Finite4.COMBINED_REVIEW.json")',"source snapshot authentic review files");
 rep('scope["schema"]=="p196-r95-finite-survivors-fixed-three-three-scope-v1"','scope["schema"]=="'+scope.schema+'"',"case-specific scope schema");
 rep('scope["new_module_count"]==3 and scope["new_endpoint_count"]==3','scope["new_module_count"]==3 and scope["new_endpoint_count"]==4',"scope endpoint cardinality");
 rep('"BLOCKED: fixed finite34/26/19 scope is not frozen"','"BLOCKED: fixed lower34/weak/finite4 scope is not frozen"',"exact inactive scope message");
 rep('review["new_module_count"]==3 and review["new_endpoint_count"]==3','review["new_module_count"]==3 and review["new_endpoint_count"]==4',"current review endpoint cardinality");
 rep(controller.match(/assert project\["schema"\]=="[^"]+"/)[0],'assert project["schema"]=="'+project.schema+'"',"case-specific project schema");
 rep('project["new_endpoint_count"]==3 and project["new_native_stages"]==9','project["new_endpoint_count"]==4 and project["new_native_stages"]==9',"project endpoint cardinality");
 rep('"modules":self.accepted,"endpoint_count":3,"explicit_imported_types":3','"modules":self.accepted,"endpoint_count":4,"explicit_imported_types":4',"accurate four-endpoint cohort receipt");
 wp("Verify Serotine95 finite survivor34, survivor26 and survivor19 standalone","Verify Serotine95 extended lower34, weak interface and finite4 standalone","workflow case title");
 wp("Check three unchanged finite modules, three endpoints, original reviews and exact old receipts","Check three unchanged modules, four endpoints, original reviews and exact old receipts","workflow fixed scope label");
 return {scope,project,projectText,inventory,inventoryText,descriptor,controller,workflow,patches,workflowPatches,inputPins:pins,controllerPin:pin(controller),workflowPin:pin(workflow),projectPin:pin(projectText),inventoryPin:pin(inventoryText)};
}
