function buildFPPPreflight(base,config) {
 const start=base.indexOf("def preflight("),end=base.indexOf("def bind_restored(");
 let s=base.slice(start,end);const original=s,groups=[];
 const rep=(name,before,after,occurrences=null)=>{const n=s.split(before).length-1;if(!n||(occurrences!==null&&n!==occurrences))throw Error("Preflight exact span "+name);groups.push({name,before,after,occurrences:n});s=s.split(before).join(after);};
 rep("route",".github/workflows/research-f86-fourteen-third-column-native-20261225.yml",config.workflow);
 const rstart=s.indexOf("    required = set(CODE)"),rend=s.indexOf("    need(required.issubset");
 rep("required_current_authorities",s.slice(rstart,rend),
'    required = set(CODE) | {\n'+
'        "WORKFLOW.yml","ACTUAL_NATIVE_CLAIM.json","accepted_imports.json","runtime_manifest.json",\n'+
'        "ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","CONTROL_REVIEW_REQUIREMENTS.json",\n'+
'        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE_CONTRACT.json","BASELINE50_PRESERVATION.json",\n'+
'        "SOURCE_CURRENT_BINDINGS.json","ORIGINAL_SELECTED_CUSTODY_BINDINGS.json","ROOT_NATIVE_ACCEPTANCE.json",\n'+
'        "THIRD_ACCEPTED_COMPONENT.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED51_HANDOFF.json",\n'+
'        "CONTROLLER_DELTA.json","WORKFLOW_DELTA.json","CONFIG_DELTA.json"}\n'+
'    required |= {a[k] for a in EXACT_SOURCE_AUTHORITIES.values() for k in ("file","bindings_file")}\n');
 rep("genuine_status","PASS_FOURTEEN_THIRD_COLUMN50_SOURCE_CONTROL_REVIEW_INACTIVE","PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE");
 rep("input_handoff","ACCEPTED50_HANDOFF.json","ACCEPTED51_HANDOFF.json");
 rep("import_count",'"expected_import_count":50','"expected_import_count":51');
 rep("targets_count","and len(targets) == 1 and pins", "and len(targets) == 3 and pins");
 rep("source_binding_message","Exact ThirdColumn source or genuine review bindings differ","Exact Fourth, Pruning, Fifth sources or genuine review bindings differ");
 rep("endpoint_order",
'    need(len(endpoints) == 1 and endpoints[0]["module"] == targets[0]["module"]\n'+
'         and endpoints[0]["endpoint"] == EXACT_ENDPOINTS[targets[0]["module"]],\n'+
'         "Exactly one complete original17/14 endpoint required")',
'    need(len(endpoints) == 3 and [e["module"] for e in endpoints] == [t["module"] for t in targets]\n'+
'         and [e["endpoint"] for e in endpoints] == [EXACT_ENDPOINTS[t["module"]] for t in targets],\n'+
'         "Exactly three ordered complete original17/14 endpoints required")');
 rep("source_imports",'target["source_imports"] == [FOURTEEN_MODULE]','target["source_imports"] == EXACT_TARGET_IMPORTS[name]');
 rep("genuine_source_message","Genuine current b568 source review or full-type schema differs","Genuine current per-target source review or full-type schema differs");
 rep("retained_conclusion",'endpoint["retained_full_previous_conclusions"] is True','endpoint[EXACT_RETENTION_KEYS[name]] is True');
 rep("current_source_boundary","validate_third_column_boundary(","validate_current_source_boundary(");
 rep("ordered_available_imports",
'    need(targets[0]["module"] not in modules and set(targets[0]["source_imports"]).issubset(modules)\n'+
'         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA\n'+
'         and {t["module"]:t["source_imports"] for t in targets} == handoff["target_graph"],\n'+
'         "Current sole target imports an unavailable object or runtime changed")',
'    available = set(modules)\n'+
'    for target in targets:\n'+
'        need(target["module"] not in available and set(target["source_imports"]).issubset(available),\n'+
'             "Target imports a later or unavailable object")\n'+
'        available.add(target["module"])\n'+
'    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA\n'+
'         and {t["module"]:t["source_imports"] for t in targets} == handoff["target_graph"],\n'+
'         "Exact sequential source graph or runtime differs")');
 if(config.task_fence!==1){rep("current_claim_fence",'claim["fence"] == 1','claim["fence"] == '+config.task_fence);rep("current_pins_fence",'pins["native_task_fence"] == 1','pins["native_task_fence"] == '+config.task_fence);}
 return {original,current:s,groups};
}