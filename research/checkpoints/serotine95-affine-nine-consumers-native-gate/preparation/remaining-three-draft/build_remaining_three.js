function buildRemainingThreeSources(I,U,G){
 const C=I.config,files={},checks=[];
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=t=>{const b=U.utf8encode(t),s=G.gitCreate(b.length);G.update(s,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(s)};};
 const auth=(x,name)=>{need(name+"_text",typeof x?.content==="string");const p=pin(x.content);need(name+"_git",p.git_blob===x.sha);return p;};
 const expected=["FourElevenThirteenAffineIncomingProfile","Source35FifthColumnConstraint","TenTwelveElevenNineIncomingProfile"];
 const targets=[],modules=[];
 need("fixed_counts",eq(C.counts,{new_modules:3,full_endpoints:7,native_stages:9,old_modules:5}));
 need("three_actual_source_sets",I.targets.length===3);
 for(let i=0;i<I.targets.length;i++){
  const set=I.targets[i],sp=auth(set.source,"target"+i+"_source"),ap=auth(set.audit,"target"+i+"_audit"),rp=auth(set.peer,"target"+i+"_peer"),r=JSON.parse(set.peer.content);
  const module="P196.Actual196NongrowthAdjacency."+expected[i],source=set.source.content,audit=set.audit.content;
  need("target"+i+"_module",r.module===module);
  need("target"+i+"_genuine_schema_status",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
  need("target"+i+"_real_review_pass",r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false);
  need("target"+i+"_reviewed_pair",r.reviewed_commit===set.source.commit);
  for(const [role,x,p]of[["source",set.source,sp],["audit",set.audit,ap]]){
   const v=r[role];need("target"+i+"_"+role+"_origin",v.commit===x.commit&&v.path===x.path);
   need("target"+i+"_"+role+"_pins",v.bytes===p.bytes&&v.sha256===p.sha256&&v.git_blob_sha1===p.git_blob);
  }
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
  need("target"+i+"_only_original_imports",imports.every(m=>JSON.parse(I.baseline.project).old_modules.some(x=>x.module===m)));
  need("target"+i+"_audit_import",eq([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim()),[module]));
  const ds=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],ex=[...audit.matchAll(/^example\b/gm)],ends=ds.map(d=>module+"."+d[1]);
  need("target"+i+"_ordered_full_endpoints",eq(ends,r.endpoints)&&ex.length===ends.length);
  const rawPublic={},rawExpanded={},publicTypes={},expandedTypes={};
  for(let j=0;j<ds.length;j++){
   const d=ds[j],e=ex[j],name=ends[j];rawPublic[name]=source.slice(d.index+d[0].length,source.indexOf(":=",d.index+d[0].length));rawExpanded[name]=audit.slice(e.index+e[0].length,audit.indexOf(":=",e.index+e[0].length));publicTypes[name]=rawPublic[name].trim();expandedTypes[name]=rawExpanded[name].trim();
   need("target"+i+"_endpoint"+j+"_full_audit",publicTypes[name]===expandedTypes[name]);
  }
  need("target"+i+"_peer_full_types",eq(r.full_public_types,publicTypes)&&eq(r.full_expanded_types,expandedTypes)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const prints=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),aprints=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),resolved=prints.map(x=>x.includes(".")?x:module+"."+x);
  need("target"+i+"_axiom_print_inventory",eq(resolved,ends)&&eq(aprints,ends));
  const ns=source.indexOf("namespace "+module+"\n"),ne=source.lastIndexOf("end "+module);
  need("target"+i+"_namespace_print_placement",ns>=0&&ne>ns&&[...source.matchAll(/^#print axioms (.+)$/gm)].every(m=>ns<m.index&&m.index<ne));
  for(const [option,value]of[["autoImplicit","false"],["Elab.async","false"]])need("target"+i+"_source_"+option,source.includes("set_option "+option+" "+value));
  need("target"+i+"_copied_options_exact",source===set.source.content&&audit===set.audit.content);
  const sn="sources/"+expected[i]+".lean.txt",an="sources/ImportedAudit"+(i+1)+".lean.txt",rn="reviews/"+expected[i]+".COMBINED_REVIEW.json";
  files[sn]=source;files[an]=audit;files[rn]=set.peer.content;
  const target={module,endpoints:ends,source_origin_commit:set.source.commit,source_origin_path:set.source.path,source_path:C.prefix+"/"+sn,source_bytes:sp.bytes,source_sha256:sp.sha256,source_git_blob:sp.git_blob,audit_origin_commit:set.audit.commit,audit_origin_path:set.audit.path,audit_path:C.prefix+"/"+an,audit_bytes:ap.bytes,audit_sha256:ap.sha256,audit_git_blob:ap.git_blob,imports,source_axiom_commands:prints,audit_axiom_commands:aprints,source_axiom_namespace:module,source_axiom_resolved_endpoints:resolved,explicit_imported_types:ends.length,original_source_review:{commit:set.peer.commit,path:set.peer.path,...rp,local_file:rn},source_or_audit_edited:false};
  targets.push(target);modules.push({module,endpoints:ends,full_public_types:publicTypes,full_expanded_types:expandedTypes,raw_public_types:rawPublic,raw_expanded_types:rawExpanded});
 }
 need("seven_endpoints",targets.reduce((n,t)=>n+t.endpoints.length,0)===7);
 need("fixed_endpoint_partition",eq(targets.map(t=>t.endpoints.length),[1,2,4]));
 need("repaired_ten_twelve_last",targets[2].source_origin_commit==="ef519142772cfec434797d57b40eb7aa8d69d57c"&&targets[2].audit_origin_commit==="ef519142772cfec434797d57b40eb7aa8d69d57c");
 need("accepted_nine_fourteen_ten_two_excluded",targets.every(t=>!t.module.endsWith(".NineFourteenTenTwoIncomingProfile")));
 need("accepted_nine_two_excluded",targets.every(t=>!t.module.endsWith(".NineTwoSevenAffineIncomingProfile")));
 need("prior_six_targets_not_reselected",targets.every(t=>!JSON.parse(I.baseline.scope).targets.some(b=>b.module===t.module)));
 need("accepted_obstructions_excluded",targets.every(t=>!t.module.endsWith(".ThirteenEighteenIncomingObstruction")&&!t.module.endsWith(".ThirteenSevenOneZeroObstruction")));
 const types={schema:JSON.parse(I.baseline.types).schema,new_module_count:3,new_endpoint_count:7,modules};
 const scope=JSON.parse(I.baseline.scope);Object.assign(scope,{schema:"p196-r95-affine-nine-consumers-fixed-three-scope-v1",status:"UNFROZEN",activation_branch:C.activation_branch,source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets,new_module_count:3,new_endpoint_count:7,new_native_stages:9});
 const project=JSON.parse(I.baseline.project);project.new_module_count=3;project.new_endpoint_count=7;project.new_native_stages=9;project.new_modules=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(t=>t.module).concat(targets.map(t=>t.module));project.project_edges=Object.fromEntries(project.old_modules.concat(project.new_modules).map(t=>[t.module,t.imports.filter(x=>x.startsWith("P196."))]));
 need("five_original_project_nodes_unchanged",eq(project.old_modules,JSON.parse(I.baseline.project).old_modules)&&project.old_modules.length===5);
 const seen=new Set();for(const node of project.old_modules.concat(project.new_modules)){need(node.module+"_topological",node.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(node.module);}
 files["scope.json"]=json(scope);files["PROJECT_CLOSURE.json"]=json(project);files["FULL_TYPE_INVENTORY.json"]=json(types);
 const descriptor=U.sha256(U.utf8encode(stable(targets)));
 return{I,U,G,C,files,checks,need,eq,json,pin,auth,stable,targets,types,scope,project,descriptor};
}



function buildRemainingThreeEngine(S,I,U,G,pythonRegions){
 const C=I.config,checks=S.checks;
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const base=I.baseline.source_control;let current=base;const patches=[];
 function patch(label,before,after){need("single_patch_"+label,current.split(before).length===2);current=current.replace(before,after);patches.push({label,before,after});}
 function assignment(name,value){const re=new RegExp("^"+name+"=(\\[[\\s\\S]*?^\\]|\\{[\\s\\S]*?^\\})","m"),m=current.match(re);need("assignment_"+name,!!m);patch(name,m[0],name+"="+JSON.stringify(value,null,1));}
 patch("description","\"\"\"Inactive fixed six-module/full-ten successor with five original import-only modules.\"\"\"","\"\"\"Inactive three remaining modules/full-seven successor with five original import-only modules.\"\"\"");
 assignment("EXPECTED_MODULES",S.targets.map(t=>t.module));assignment("EXPECTED_ENDPOINTS",S.targets.flatMap(t=>t.endpoints));
 patch("target_descriptor",'TARGET_DESCRIPTOR_SHA="'+JSON.parse(I.baseline.contract).target_descriptor_sha256+'"','TARGET_DESCRIPTOR_SHA="'+S.descriptor+'"');
 const oldInput=JSON.parse(current.match(/^INPUT_PINS=(\{[\s\S]*?^\})/m)[1]),newInput=clone(oldInput);
 for(const n of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const p=pin(S.files[n]);newInput[n]={bytes:p.bytes,sha256:p.sha256};}
 assignment("INPUT_PINS",newInput);
 const oldReviewFiles=JSON.parse(I.baseline.scope).targets.map(t=>t.original_source_review.local_file);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const a=JSON.parse(current.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?^\\])","m"))[1]);const at=a.findIndex(x=>oldReviewFiles.includes(x));need(name+"_old_reviews_exact",a.filter(x=>oldReviewFiles.includes(x)).length===6);a.splice(at,6,...S.targets.map(t=>t.original_source_review.local_file));assignment(name,a);}
 patch("scope_schema","\"p196-r95-affine-nine-consumers-fixed-six-scope-v1\"","\"p196-r95-affine-nine-consumers-fixed-three-scope-v1\"");
 patch("scope_counts","assert scope[\"new_module_count\"]==6 and scope[\"new_endpoint_count\"]==10","assert scope[\"new_module_count\"]==3 and scope[\"new_endpoint_count\"]==7");
 patch("scope_stages","assert scope[\"old_module_count\"]==5 and scope[\"new_native_stages\"]==18","assert scope[\"old_module_count\"]==5 and scope[\"new_native_stages\"]==9");
 patch("review_counts","assert review[\"new_module_count\"]==6 and review[\"new_endpoint_count\"]==10","assert review[\"new_module_count\"]==3 and review[\"new_endpoint_count\"]==7");
 patch("review_stages","assert review[\"old_module_count\"]==5 and review[\"new_native_stages\"]==18","assert review[\"old_module_count\"]==5 and review[\"new_native_stages\"]==9");
 patch("project_modules","assert project[\"old_module_count\"]==5 and project[\"new_module_count\"]==6","assert project[\"old_module_count\"]==5 and project[\"new_module_count\"]==3");
 patch("project_counts","assert project[\"new_endpoint_count\"]==10 and project[\"new_native_stages\"]==18","assert project[\"new_endpoint_count\"]==7 and project[\"new_native_stages\"]==9");
 patch("actual_stage_receipt_count","assert len(self.receipts)==18 and len(self.accepted)==6","assert len(self.receipts)==9 and len(self.accepted)==3");
 patch("accepted_endpoint_summary","\"modules\":self.accepted,\"endpoint_count\":10,\"explicit_imported_types\":10,","\"modules\":self.accepted,\"endpoint_count\":7,\"explicit_imported_types\":7,");
 patch("accepted_native_summary","\"strict_compilations\":6,\"official_same_object_replays\":6,\"native_processes\":18,","\"strict_compilations\":3,\"official_same_object_replays\":3,\"native_processes\":9,");
 patch("collector_audit_range","for index in range(1,7):","for index in range(1,4):");
 let inverse=current;for(const p of [...patches].reverse()){need("inverse_unique_"+p.label,inverse.split(p.after).length===2);inverse=inverse.replace(p.after,p.before);}need("whole_controller_inverse",inverse===base);
 const beforeRegions=pythonRegions(base),afterRegions=pythonRegions(current);
 need("exact_35_region_inventory",beforeRegions.length===35&&afterRegions.length===35&&JSON.stringify(beforeRegions.map(x=>[x.name,x.kind]))===JSON.stringify(afterRegions.map(x=>[x.name,x.kind])));
 const expectedChanged=["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute","collect"];
 const actualChanged=beforeRegions.filter((x,i)=>x.body!==afterRegions[i].body).map(x=>x.name);
 need("only_six_expected_region_changes",JSON.stringify(expectedChanged)===JSON.stringify(actualChanged));
 const regions=beforeRegions.map((x,i)=>({name:x.name,kind:x.kind,before:pin(x.body),after:pin(afterRegions[i].body),byte_identical:x.body===afterRegions[i].body}));
 for(const x of regions.filter(x=>!expectedChanged.includes(x.name)))need("unchanged_whole_region_"+x.name,x.byte_identical);
 need("all_native_methods_except_execute_exact",regions.filter(x=>x.name.startsWith("NativeGate.")&&!["NativeGate.execute","NativeGate.stage.kill_group","NativeGate.stage.interrupt"].includes(x.name)).every(x=>x.byte_identical));
 need("both_stage_closures_exact",regions.filter(x=>["NativeGate.stage.kill_group","NativeGate.stage.interrupt"].includes(x.name)).every(x=>x.byte_identical));
 need("strict_flags_and_limits_exact",current.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&current.includes("CAP=8*1024**3")&&current.includes("BUDGET=1200"));
 need("exact3_3_9_full7_success_receipt",current.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9')&&current.includes('"endpoint_count":7,"explicit_imported_types":7'));
 let workflow=I.baseline.workflow;const workflowPatches=[
 {label:"workflow_title",before:"name: Verify Serotine95 six affine profiles with ten complete endpoints",after:"name: Verify Serotine95 three remaining affine consumers with seven complete endpoints"},
 {label:"preflight_label",before:"- name: Check six reviewed modules, ten endpoints and five original imports",after:"- name: Check three reviewed modules, seven endpoints and five original imports"},
 {label:"native_label",before:"- name: Six strict compiles, official same-object replays and ten-type imported audits",after:"- name: Three strict compiles, official same-object replays and seven-type imported audits"}
 ];
 for(const p of workflowPatches){need("workflow_unique_"+p.label,workflow.split(p.before).length===2);workflow=workflow.replace(p.before,p.after);}
 let wi=workflow;for(const p of [...workflowPatches].reverse()){need("workflow_inverse_"+p.label,wi.split(p.after).length===2);wi=wi.replace(p.after,p.before);}need("whole_workflow_inverse",wi===I.baseline.workflow);
 const withoutLabels=t=>t.split("\n").filter(l=>!/^name:|^\s+- name:/.test(l)).join("\n");
 need("all_workflow_operations_exact",withoutLabels(workflow)===withoutLabels(I.baseline.workflow));
 const roles=clone(JSON.parse(I.baseline.contract).roles);
 roles.controller={...roles.controller,...pin(current)};roles.workflow={...roles.workflow,...pin(workflow)};roles.project_closure={...roles.project_closure,...pin(S.files["PROJECT_CLOSURE.json"])};
 const contract=clone(JSON.parse(I.baseline.contract));Object.assign(contract,{reviewed_commit:null,source_snapshot:null,new_module_count:3,new_endpoint_count:7,new_native_stages:9,target_descriptor_sha256:S.descriptor,roles});
 const dir=new Map(I.baselineDirectory.filter(x=>x.type==="file").map(x=>[x.name,x]));
 for(const [role,p]of Object.entries(roles)){if(["controller","workflow","project_closure"].includes(role))continue;const name=p.path.split("/").pop(),m=dir.get(name);need("unchanged_role_metadata_"+role,m?.sha===p.git_blob&&m.size===p.bytes);}
 need("baseline_peer_authentic",pin(I.baselinePeer.content).git_blob===I.baselinePeer.sha);
 const br=JSON.parse(I.baselinePeer.content);need("baseline_peer_actual_core",br.reviewed_commit===C.baseline_core);need("baseline_peer_pass",br.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&br.checks_failed===0&&br.blockers.length===0);
 S.files["prepare_affine_nine_consumers_gate.py"]=current;
 S.files["research-serotine95-affine-nine-consumers.yml.txt"]=workflow;
 S.files["CONTROL_REVIEW_CONTRACT.json"]=json(contract);
 S.files["CONTROL_DELTA.json"]=json({schema:"p196-affine-remaining-three-control-delta-v1",baseline_core:C.baseline_core,baseline_complete:C.baseline_final,controller:{path:C.prefix+"/prepare_affine_nine_consumers_gate.py",before:pin(base),after:pin(current),substitutions:patches,whole_forward_inverse:true},workflow:{path:C.prefix+"/research-serotine95-affine-nine-consumers.yml.txt",before:pin(I.baseline.workflow),after:pin(workflow),substitutions:workflowPatches,whole_forward_inverse:true,operations_byte_identical:true},change_scope:"Only selected target/input identities, literal fixed counts, the scope label, collector audit range and descriptive labels. Strict runtime/parser/resource/restoration behavior unchanged."});
 S.files["FUNCTION_BINDINGS.json"]=json({schema:"p196-affine-remaining-three-function-bindings-v1",baseline_commit:C.baseline_core,total_regions:35,non_nested_callables:32,unchanged_non_nested_callables:27,exact_nested_closures:2,changed_non_nested_callables:expectedChanged.filter(x=>x!=="NativeGate"),regions});
 S.roles=roles;S.contract=contract;S.controllerPatches=patches;S.workflowPatches=workflowPatches;S.functionBindings=regions;S.changedCallables=expectedChanged.filter(x=>x!=="NativeGate");
 return S;
}

function finishRemainingThreeMetadata(S,I,U,G){
 const C=I.config,files=S.files,checks=S.checks;
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const json=x=>JSON.stringify(x,null,2)+"\n",pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const baselinePeer={commit:I.baselinePeer.commit,path:I.baselinePeer.path,...pin(I.baselinePeer.content)};
 files["remaining-three-baseline/prepare_affine_nine_consumers_gate.py"]=I.baseline.source_control;
 files["remaining-three-baseline/research-serotine95-affine-nine-consumers.yml.txt"]=I.baseline.workflow;
 files["remaining-three-baseline/COMBINED_CONTROL_REVIEW.json"]=I.baselinePeer.content;
 const oldProject=JSON.parse(I.baseline.project),oldScope=JSON.parse(I.baseline.scope),oldContract=JSON.parse(I.baseline.contract);
 need("same_five_imports_and_standard_modules",same(oldProject.old_modules,S.project.old_modules)&&same(oldProject.standard_modules,S.project.standard_modules)&&S.project.old_module_count===5);
 need("all_original_restore_roles_unchanged",Object.keys(S.roles).filter(k=>!["controller","workflow","project_closure"].includes(k)).every(k=>same(S.roles[k],oldContract.roles[k])));
 need("all_selected_imports_original",S.targets.every(t=>t.imports.every(m=>S.project.old_modules.some(x=>x.module===m))));
 need("previous_six_targets_all_excluded",S.targets.every(t=>oldScope.targets.every(b=>b.module!==t.module)));
 need("fixed_selected_counts",S.scope.new_module_count===3&&S.scope.new_endpoint_count===7&&S.scope.new_native_stages===9);
 need("core_freeze_fields_null",S.scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S.scope[k]===null)&&S.contract.reviewed_commit===null&&S.contract.source_snapshot===null);
 need("three_genuine_source_reviews_present",S.targets.length===3&&S.targets.every(t=>/^[a-f0-9]{40}$/.test(t.original_source_review.commit)));
 need("no_selected_source_or_audit_edited",S.targets.every(t=>t.source_or_audit_edited===false));
 files["SOURCE_API_BINDINGS.json"]=json({schema:"p196-affine-remaining-three-source-api-bindings-v1",targets:S.targets.map((t,i)=>({module:t.module,source:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},genuine_source_review:t.original_source_review,endpoints:t.endpoints,imports:t.imports,source_and_audit_unedited:true,public_and_expanded_trimmed_types_equal:true,raw_types_equal:same(S.types.modules[i].raw_public_types,S.types.modules[i].raw_expanded_types),native_status:i===2?"REPAIRED_SOURCE_RETRY_PENDING":"CURRENT_SOURCE_FIRST_NATIVE_ATTEMPT_PENDING"})),old_module_count:5,new_module_count:3,new_endpoint_count:7,source_math_reproved:false});
 files["BASELINE_BINDINGS.json"]=json({schema:"p196-affine-remaining-three-baseline-v1",base_commit:C.base,base_tree:C.base_tree,reviewed_engine:C.baseline_core,complete_baseline:C.baseline_final,genuine_control_baseline:baselinePeer,controller:{commit:C.baseline_core,path:C.prefix+"/prepare_affine_nine_consumers_gate.py",...pin(I.baseline.source_control)},workflow:{commit:C.baseline_core,path:C.prefix+"/research-serotine95-affine-nine-consumers.yml.txt",...pin(I.baseline.workflow)},baseline_roles:oldContract.roles,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",runtime_original_preflight_and_restoration:"Previously accepted restoration reused unchanged; no preparation-time execution.",latest_original_result:C.latest_original_result,accepted_module_reexecution:0,new_native_actions:0,original_endpoint_requests:0});
 files["NATIVE_ATTEMPT_LINEAGE.json"]=json({schema:"p196-affine-remaining-three-native-lineage-v1",prior:C.latest_original_result,successor:{target_order:S.targets.map(t=>t.module),counts:C.counts,first_native_attempt_source_pairs:S.targets.slice(0,2).map(t=>({module:t.module,source_commit:t.source_origin_commit})),repaired_source_retry:{module:S.targets[2].module,source_origin:S.targets[2].source_origin_commit,source_review:S.targets[2].original_source_review},prior_six_targets_excluded:true,accepted_nine_fourteen_ten_two_excluded:true,accepted_nine_two_excluded:true,accepted_obstructions_excluded:true,old_import_only_modules:S.project.old_modules.map(x=>x.module),source_api_reviews:S.targets.map(t=>t.original_source_review),original_endpoint_requests:0,accepted_native_reexecutions:0,new_native_actions:0},scope_note:"Independent source reviews and prior mathematical helpers are reused; this preparation gives no new theorem acceptance."});
 const rawFrames=[["scope.json",I.baseline.scope],["PROJECT_CLOSURE.json",I.baseline.project],["FULL_TYPE_INVENTORY.json",I.baseline.types],["CONTROL_REVIEW_CONTRACT.json",I.baseline.contract]].map(([path,before])=>({path,before,after:files[path],before_pin:pin(before),after_pin:pin(files[path]),inverse_rule:"Replace the complete after text with the complete before text."}));
 files["METADATA_DELTA.json"]=json({schema:"p196-affine-remaining-three-metadata-delta-v1",frames:rawFrames,complete_raw_forward_inverse:true,unchanged_role_files:Object.entries(S.roles).filter(([k])=>!["controller","workflow","project_closure"].includes(k)).map(([role,p])=>({role,...p})),old_project_nodes_unchanged:true,old_original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",raw_source_audit_layout_note:"Exact paired source/audit copies; complete type equality uses the existing trim semantics. Raw layouts are separately retained."});
 files["READINESS.json"]=json({schema:"p196-affine-remaining-three-readiness-v1",status:"SOURCE_AND_INACTIVE_CONTROLS_PREPARED_REVIEWS_PENDING",source_snapshot:null,source_api_reviews_complete:true,root_control_review:null,independent_control_review:null,original_custody_ready:true,original_restoration_unchanged:true,counts:C.counts,activation_branch:C.activation_branch,activation_performed:false,new_native_actions:0,accepted_module_reexecution:0,original_endpoint_requests:0,workflow_operations_byte_identical:true,workflow_display_labels:"Current three modules and seven complete endpoints; all commands/resources unchanged."});
 files["CHECKPOINT.md"]="# Three remaining modules / seven complete endpoints\n\nThe fixed order is FourEleven repair (1), Source35 syntax repair (2), then TenTwelve unused-binder repair (4). FourEleven and Source35 were unattempted in the relevant earlier run51948507121. TenTwelve failed only three strict unused-variable checks; selected sourceef519 preserves all public types/audit and every proof body, with genuine R13469e3 source review. The source generator copies each actual pair and independent report unchanged.\n\nAccepted NineFourteenTenTwo, NineTwo, both obstructions, and every target from the separate six-profile cohort are excluded. Five original import-only modules and their exact provider/restorer/custody bindings remain unchanged. There is no accepted-module compilation or replay.\n\nThe strict compile/replay/audit/resource/parser/cleanup algorithms are unchanged. Only fixed selected identities/counts and collector audit range change; workflow substitutions are display labels. The large TenTwelve module is last. All32 callable bodies and two closures are accounted for.\n\nScope remains UNFROZEN. The actual six-profile outcome must be preserved in the final base, and genuine current control reviews must bind the immutable executable core before Root activation. No native process, object intake, original endpoint or ref action occurs in preparation.\n";
 files["AUTHOR_CHECKS.json"]=json({schema:"p196-affine-remaining-three-author-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,scope:"Actual source/API identities and complete imported types; exact bounded control inverse, callable comparison, and original restoration metadata reuse.",native_execution:false,independent_control_approval:false,original_endpoint_requests:0});
 const manifest={schema:"p196-affine-remaining-three-preparation-manifest-v1",status:"INACTIVE_PREPARATION_CURRENT_CONTROL_REVIEWS_PENDING",source_snapshot:null,reviewed_commit:null,parent_commit:C.base,parent_tree:C.base_tree,additional_parent_commits:C.additional_parents,reviewed_engine:C.baseline_core,baseline_control_review:baselinePeer,preparation_branch:null,activation_branch:C.activation_branch,prefix:C.prefix,counts:C.counts,target_descriptor_sha256:S.descriptor,controller_patches:S.controllerPatches.length,workflow_patches:S.workflowPatches.length,complete_callable_regions:32,unchanged_callable_regions:27,exact_nested_closures:2,changed_callable_regions:S.changedCallables,source_api_reviews:S.targets.map(t=>t.original_source_review),roles:S.roles,original_objects_inherited:true,new_original_grafts:0,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",genuine_current_control_reviews:null,active_workflow_written:false,files:Object.fromEntries(Object.entries(files).map(([n,t])=>[n,pin(t)])),historical_unselected_preparation_inputs:["preparation/build_ready_six.js","preparation/build_four_remaining.js","preparation/build_four_case_repair.js","CASE_REPAIR_SOURCE_DELTA.json"],selected_preparation_builder:"preparation/build_remaining_three.js"};
 files["PREPARATION_MANIFEST.json"]=json(manifest);
 return {config:C,files,checks,targets:S.targets,types:S.types,scope:S.scope,project:S.project,descriptor:S.descriptor,roles:S.roles,contract:S.contract,controllerPatches:S.controllerPatches,workflowPatches:S.workflowPatches,functionBindings:S.functionBindings,changedCallables:S.changedCallables,manifest,metadataFrames:rawFrames};
}

function finalizeRemainingThree(O,I,builderSource,U,G){
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const files={...O.files,"preparation/build_remaining_three.js":builderSource,"preparation/REMAINING_THREE_INPUTS.json":JSON.stringify(I,null,2)+"\n"};
 const m=JSON.parse(files["PREPARATION_MANIFEST.json"]);
 for(const k of ["METADATA_DELTA.json","PREPARATION_MANIFEST.json","PUBLICATION_READBACK.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"])delete m.files[k];
 for(const n of ["preparation/build_remaining_three.js","preparation/REMAINING_THREE_INPUTS.json"])m.files[n]=pin(files[n]);
 m.dependency_invariant={old_import_count:5,new_original_grafts:0,new_original_payload_reads:0,all_original_restore_role_pins_unchanged:true};
 m.metadata_before_snapshot=I.config.base;
 files["PREPARATION_MANIFEST.json"]=JSON.stringify(m,null,2)+"\n";
 const meta=JSON.parse(files["METADATA_DELTA.json"]);
 meta.frames.push({path:"PREPARATION_MANIFEST.json",before:I.baseline_manifest,after:files["PREPARATION_MANIFEST.json"],before_pin:pin(I.baseline_manifest),after_pin:pin(files["PREPARATION_MANIFEST.json"]),inverse_rule:"Replace the complete after text with the complete before text."});
 meta.baseline_metadata_commit=I.config.base;
 files["METADATA_DELTA.json"]=JSON.stringify(meta,null,2)+"\n";
 return files;
}
