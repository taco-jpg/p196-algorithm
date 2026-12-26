function pythonRegions(text){
 const lines=text.match(/[^\n]*\n|[^\n]+$/g)||[],starts=[];let p=0;
 for(let i=0;i<lines.length;i++){const line=lines[i],m=/^( *)(def|class) ([A-Za-z_]\w*)\b/.exec(line);if(m)starts.push({line:i,offset:p,indent:m[1].length,kind:m[2],short:m[3]});p+=line.length;}
 const offsets=[];p=0;for(const line of lines){offsets.push(p);p+=line.length;}offsets.push(p);
 return starts.map(x=>{
 let end=x.line+1;
 while(end<lines.length){const line=lines[end];if(line.trim()!==""&&!/^\s*#/.test(line)){const ind=/^ */.exec(line)[0].length;if(ind<=x.indent)break;}end++;}
 const parents=starts.filter(y=>y.line<x.line&&y.indent<x.indent).filter(y=>{for(let i=y.line+1;i<x.line;i++){if(lines[i].trim()&&!/^\s*#/.test(lines[i])&&/^ */.exec(lines[i])[0].length<=y.indent)return false;}return true;});
 return {name:[...parents.map(y=>y.short),x.short].join("."),kind:x.kind,body:text.slice(x.offset,offsets[end]),line:x.line+1};
 });
}


function buildFourRemainingSources(I,U,G){
 const C=I.config,files={},checks=[];
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=t=>{const b=U.utf8encode(t),s=G.gitCreate(b.length);G.update(s,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(s)};};
 const auth=(x,name)=>{need(name+"_text",typeof x?.content==="string");const p=pin(x.content);need(name+"_git",p.git_blob===x.sha);return p;};
 const expected=["NineFourteenTenTwoIncomingProfile","TenTwelveElevenNineIncomingProfile","FourElevenThirteenAffineIncomingProfile","Source35FifthColumnConstraint"];
 const targets=[],modules=[];
 need("fixed_counts",eq(C.counts,{new_modules:4,full_endpoints:8,native_stages:12,old_modules:5}));
 need("four_actual_source_sets",I.targets.length===4);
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
 need("eight_endpoints",targets.reduce((n,t)=>n+t.endpoints.length,0)===8);
 need("accepted_nine_two_excluded",targets.every(t=>!t.module.endsWith(".NineTwoSevenAffineIncomingProfile")));
 need("repaired_source35_last",targets[3].source_origin_commit==="21c60b6f3b216a272de3ad28dba026d63478ea8e");
 need("accepted_obstructions_excluded",targets.every(t=>!t.module.endsWith(".ThirteenEighteenIncomingObstruction")&&!t.module.endsWith(".ThirteenSevenOneZeroObstruction")));
 const types={schema:JSON.parse(I.baseline.types).schema,new_module_count:4,new_endpoint_count:8,modules};
 const scope=JSON.parse(I.baseline.scope);Object.assign(scope,{schema:"p196-r95-affine-nine-consumers-fixed-four-scope-v1",status:"UNFROZEN",activation_branch:C.activation_branch,source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets,new_module_count:4,new_endpoint_count:8,new_native_stages:12});
 const project=JSON.parse(I.baseline.project);project.new_module_count=4;project.new_endpoint_count=8;project.new_native_stages=12;project.new_modules=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(t=>t.module).concat(targets.map(t=>t.module));project.project_edges=Object.fromEntries(project.old_modules.concat(project.new_modules).map(t=>[t.module,t.imports.filter(x=>x.startsWith("P196."))]));
 need("five_original_project_nodes_unchanged",eq(project.old_modules,JSON.parse(I.baseline.project).old_modules)&&project.old_modules.length===5);
 const seen=new Set();for(const node of project.old_modules.concat(project.new_modules)){need(node.module+"_topological",node.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(node.module);}
 files["scope.json"]=json(scope);files["PROJECT_CLOSURE.json"]=json(project);files["FULL_TYPE_INVENTORY.json"]=json(types);
 const descriptor=U.sha256(U.utf8encode(stable(targets)));
 return{I,U,G,C,files,checks,need,eq,json,pin,auth,stable,targets,types,scope,project,descriptor};
}


function buildFourRemainingEngine(S,I,U,G,pythonRegions){
 const C=I.config,B=I.baseFiles,checks=S.checks;
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const base=I.baseline.source_control;let current=base;const patches=[];
 function patch(label,before,after){need("single_patch_"+label,current.split(before).length===2);current=current.replace(before,after);patches.push({label,before,after});}
 function assignment(name,value){const re=new RegExp("^"+name+"=(\\[[\\s\\S]*?^\\]|\\{[\\s\\S]*?^\\})","m"),m=current.match(re);need("assignment_"+name,!!m);patch(name,m[0],name+"="+JSON.stringify(value,null,1));}
 patch("description",'"""Inactive fixed six-module/full-twelve successor with five original import-only modules."""','"""Inactive fixed four-module/full-eight successor with five original import-only modules."""');
 assignment("EXPECTED_MODULES",S.targets.map(t=>t.module));assignment("EXPECTED_ENDPOINTS",S.targets.flatMap(t=>t.endpoints));
 patch("target_descriptor",'TARGET_DESCRIPTOR_SHA="'+JSON.parse(I.baseline.contract).target_descriptor_sha256+'"','TARGET_DESCRIPTOR_SHA="'+S.descriptor+'"');
 const oldInput=JSON.parse(current.match(/^INPUT_PINS=(\{[\s\S]*?^\})/m)[1]),newInput=clone(oldInput);
 for(const n of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const p=pin(S.files[n]);newInput[n]={bytes:p.bytes,sha256:p.sha256};}
 assignment("INPUT_PINS",newInput);
 const oldReviewFiles=JSON.parse(I.baseline.scope).targets.map(t=>t.original_source_review.local_file);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){const a=JSON.parse(current.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?^\\])","m"))[1]);const at=a.findIndex(x=>oldReviewFiles.includes(x));need(name+"_old_reviews_exact",a.filter(x=>oldReviewFiles.includes(x)).length===6);a.splice(at,6,...S.targets.map(t=>t.original_source_review.local_file));assignment(name,a);}
 patch("scope_schema",'"p196-r95-affine-nine-consumers-fixed-six-scope-v1"','"p196-r95-affine-nine-consumers-fixed-four-scope-v1"');
 patch("scope_counts",'assert scope["new_module_count"]==6 and scope["new_endpoint_count"]==12','assert scope["new_module_count"]==4 and scope["new_endpoint_count"]==8');
 patch("scope_stages",'assert scope["old_module_count"]==5 and scope["new_native_stages"]==18','assert scope["old_module_count"]==5 and scope["new_native_stages"]==12');
 patch("review_counts",'assert review["new_module_count"]==6 and review["new_endpoint_count"]==12','assert review["new_module_count"]==4 and review["new_endpoint_count"]==8');
 patch("review_stages",'assert review["old_module_count"]==5 and review["new_native_stages"]==18','assert review["old_module_count"]==5 and review["new_native_stages"]==12');
 patch("project_modules",'assert project["old_module_count"]==5 and project["new_module_count"]==6','assert project["old_module_count"]==5 and project["new_module_count"]==4');
 patch("project_counts",'assert project["new_endpoint_count"]==12 and project["new_native_stages"]==18','assert project["new_endpoint_count"]==8 and project["new_native_stages"]==12');
 patch("actual_stage_receipt_count",'assert len(self.receipts)==18 and len(self.accepted)==6','assert len(self.receipts)==12 and len(self.accepted)==4');
 patch("accepted_endpoint_summary",'"modules":self.accepted,"endpoint_count":12,"explicit_imported_types":12,','"modules":self.accepted,"endpoint_count":8,"explicit_imported_types":8,');
 patch("accepted_native_summary",'"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,','"strict_compilations":4,"official_same_object_replays":4,"native_processes":12,');
 patch("collector_audit_range","for index in range(1,7):","for index in range(1,5):");
 let inverse=current;for(const p of [...patches].reverse()){need("inverse_unique_"+p.label,inverse.split(p.after).length===2);inverse=inverse.replace(p.after,p.before);}need("whole_controller_inverse",inverse===base);
 const beforeRegions=pythonRegions(base),afterRegions=pythonRegions(current);
 need("exact_35_region_inventory",beforeRegions.length===35&&afterRegions.length===35&&JSON.stringify(beforeRegions.map(x=>[x.name,x.kind]))===JSON.stringify(afterRegions.map(x=>[x.name,x.kind])));
 const expectedChanged=["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute","collect"];
 const actualChanged=beforeRegions.filter((x,i)=>x.body!==afterRegions[i].body).map(x=>x.name);
 need("only_six_expected_region_changes",JSON.stringify(expectedChanged)===JSON.stringify(actualChanged));
 const regions=beforeRegions.map((x,i)=>({name:x.name,kind:x.kind,before:pin(x.body),after:pin(afterRegions[i].body),byte_identical:x.body===afterRegions[i].body}));
 for(const x of regions.filter(x=>!expectedChanged.includes(x.name)))need("unchanged_whole_region_"+x.name,x.byte_identical);
 need("all_six_native_methods_except_execute_exact",regions.filter(x=>x.name.startsWith("NativeGate.")&&!["NativeGate.execute","NativeGate.stage.kill_group","NativeGate.stage.interrupt"].includes(x.name)).every(x=>x.byte_identical));
 need("strict_flags_and_limits_exact",current.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&current.includes("CAP=8*1024**3")&&current.includes("BUDGET=1200"));
 need("exact4_4_12_full8_success_receipt",current.includes('"strict_compilations":4,"official_same_object_replays":4,"native_processes":12')&&current.includes('"endpoint_count":8,"explicit_imported_types":8'));
 const roles=clone(JSON.parse(I.baseline.contract).roles);roles.controller={...roles.controller,...pin(current)};roles.project_closure={...roles.project_closure,...pin(S.files["PROJECT_CLOSURE.json"])};
 const contract=clone(JSON.parse(I.baseline.contract));Object.assign(contract,{reviewed_commit:null,source_snapshot:null,new_module_count:4,new_endpoint_count:8,new_native_stages:12,target_descriptor_sha256:S.descriptor,roles});
 const dir=new Map(I.baselineDirectory.filter(x=>x.type==="file").map(x=>[x.name,x]));
 for(const [role,p]of Object.entries(roles)){if(["controller","project_closure"].includes(role))continue;const name=p.path.split("/").pop(),m=dir.get(name);need("unchanged_role_metadata_"+role,m?.sha===p.git_blob&&m.size===p.bytes);}
 need("baseline_peer_authentic",pin(I.baselinePeer.content).git_blob===I.baselinePeer.sha);
 const br=JSON.parse(I.baselinePeer.content);need("baseline_peer_actual_core",br.reviewed_commit===C.baseline_core);need("baseline_peer_pass",br.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&br.checks_failed===0&&br.blockers.length===0);
 S.files["prepare_affine_nine_consumers_gate.py"]=current;S.files["CONTROL_REVIEW_CONTRACT.json"]=json(contract);
 S.files["CONTROL_DELTA.json"]=json({schema:"p196-affine-four-remaining-control-delta-v1",baseline_core:C.baseline_core,baseline_complete:C.baseline_final,original_partial_evidence:C.baseline_evidence,controller:{path:C.prefix+"/prepare_affine_nine_consumers_gate.py",before:pin(base),after:pin(current),substitutions:patches,whole_forward_inverse:true},workflow:{path:C.prefix+"/research-serotine95-affine-nine-consumers.yml.txt",before:pin(I.baseline.workflow),after:pin(I.baseline.workflow),substitutions:[],byte_identical:true},change_scope:"Only selected target/input identities, literal fixed counts, the scope label, collector audit range and descriptive text. Strict runtime/parser/resource/restoration behavior unchanged."});
 S.files["FUNCTION_BINDINGS.json"]=json({schema:"p196-affine-four-remaining-function-bindings-v1",baseline_commit:C.baseline_core,total_regions:35,non_nested_callables:32,unchanged_non_nested_callables:27,exact_nested_closures:2,changed_non_nested_callables:expectedChanged.filter(x=>x!=="NativeGate"),regions});
 S.roles=roles;S.contract=contract;S.controllerPatches=patches;S.workflowPatches=[];S.functionBindings=regions;S.changedCallables=expectedChanged.filter(x=>x!=="NativeGate");
 return S;
}
function finishFourRemainingMetadata(S,I,U,G){
 const C=I.config,B=I.baseFiles,files=S.files,checks=S.checks;
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const json=x=>JSON.stringify(x,null,2)+"\n",pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const baselinePeer={commit:I.baselinePeer.commit,path:I.baselinePeer.path,...pin(I.baselinePeer.content)};
 files["successor-baseline/prepare_affine_nine_consumers_gate.py"]=I.baseline.source_control;
 files["successor-baseline/research-serotine95-affine-nine-consumers.yml.txt"]=I.baseline.workflow;
 files["successor-baseline/COMBINED_CONTROL_REVIEW.json"]=I.baselinePeer.content;
 const oldProject=JSON.parse(I.baseline.project),oldScope=JSON.parse(I.baseline.scope),oldContract=JSON.parse(I.baseline.contract);
 need("same_five_imports_and_standard_modules",same(oldProject.old_modules,S.project.old_modules)&&same(oldProject.standard_modules,S.project.standard_modules)&&S.project.old_module_count===5);
 need("old_restore_roles_unchanged",Object.keys(S.roles).filter(k=>!["controller","project_closure"].includes(k)).every(k=>same(S.roles[k],oldContract.roles[k])));
 for(const t of S.targets.slice(0,3)){const old=oldScope.targets.find(x=>x.module===t.module);need("unchanged_selected_source_"+t.module,old.source_origin_commit===t.source_origin_commit&&old.source_origin_path===t.source_origin_path&&old.source_git_blob===t.source_git_blob);need("unchanged_selected_audit_"+t.module,old.audit_origin_commit===t.audit_origin_commit&&old.audit_origin_path===t.audit_origin_path&&old.audit_git_blob===t.audit_git_blob);need("unchanged_selected_peer_"+t.module,same(old.original_source_review,t.original_source_review));}
 need("source35_latest_pair_both_roles",S.targets[3].source_origin_commit==="21c60b6f3b216a272de3ad28dba026d63478ea8e"&&S.targets[3].audit_origin_commit==="21c60b6f3b216a272de3ad28dba026d63478ea8e");
 need("actual_current_source35_peer",S.targets[3].original_source_review.commit==="c6743b2e21dda29744af0a82bc4ffcaab66f69e7");
 need("scope_guard_and_counts_aligned",S.scope.schema==="p196-r95-affine-nine-consumers-fixed-four-scope-v1"&&S.scope.new_module_count===4&&S.scope.new_endpoint_count===8&&S.scope.new_native_stages===12);
 need("core_freeze_fields_null",S.scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S.scope[k]===null)&&S.contract.reviewed_commit===null&&S.contract.source_snapshot===null);
 files["SOURCE_API_BINDINGS.json"]=json({schema:"p196-affine-four-remaining-source-api-bindings-v1",targets:S.targets.map((t,i)=>({module:t.module,source:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},genuine_source_review:t.original_source_review,endpoints:t.endpoints,imports:t.imports,source_and_audit_unedited:true,public_and_expanded_trimmed_types_equal:true,raw_types_equal:same(S.types.modules[i].raw_public_types,S.types.modules[i].raw_expanded_types),native_status:i===3?"REPAIRED_SOURCE_RETRY_PENDING":"UNATTEMPTED_SOURCE_PENDING"})),old_module_count:5,new_module_count:4,new_endpoint_count:8,source_math_reproved:false});
 files["BASELINE_BINDINGS.json"]=json({schema:"p196-affine-four-remaining-baseline-v1",base_commit:C.base,base_tree:C.base_tree,reviewed_engine:C.baseline_core,complete_baseline:C.baseline_final,original_partial_acceptance:C.baseline_evidence,genuine_control_baseline:baselinePeer,controller:{commit:C.baseline_core,path:C.prefix+"/prepare_affine_nine_consumers_gate.py",...pin(I.baseline.source_control)},workflow:{commit:C.baseline_core,path:C.prefix+"/research-serotine95-affine-nine-consumers.yml.txt",...pin(I.baseline.workflow)},baseline_roles:oldContract.roles,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",runtime_original_preflight_and_restoration:"PASSED_IN_RUN_51943046501",original_result_partition:"TWO_ACCEPTED_ONE_FAILED_THREE_UNATTEMPTED",current_original_import_restoration:"BYTE_IDENTICAL",accepted_module_reexecution:0,new_native_actions:0});
 files["NATIVE_ATTEMPT_LINEAGE.json"]=json({schema:"p196-affine-four-remaining-native-lineage-v1",prior:{evidence_commit:C.baseline_evidence,run_id:51943046501,job_id:160597754089,attempt:1,original_terminal_status:"CLOSED1_BY_ROOT",original_log_bytes:68322,original_log_sha256:"74417ad5ef8756c1968e6a30c536695efc5eba61707dc82e9694ac5deeef898a",accepted_modules:oldScope.targets.slice(0,2).map(t=>({module:t.module,endpoints:t.endpoints,accepted_stages:3})),failed_module:oldScope.targets[2].module,failed_source_commit:oldScope.targets[2].source_origin_commit,unattempted_modules:oldScope.targets.slice(3).map(t=>t.module),saved_diagnostic:{commit:C.baseline_evidence,path:C.prefix+"/evidence/run-51943046501-1/SOURCE35_ORIGINAL_DIAGNOSTICS.txt",bytes:643,git_blob:"3008433c23e5c8a5edb1bd9e4ae3337845b83be5",sha256:"1aa6a36d63164f1c27870ded086c9dacd0c6fcb763faf6bfd6df565dc85a5037"},partition_attribution:"Root's saved original transcript review; no original log request or replay by this preparation."},successor:{target_order:S.targets.map(t=>t.module),counts:C.counts,accepted_obstructions_excluded:true,accepted_nine_two_excluded:true,source35_last:true,old_import_only_modules:S.project.old_modules.map(x=>x.module),source35_pair:"21c60b6f3b216a272de3ad28dba026d63478ea8e",source35_current_peer:S.targets[3].original_source_review,original_endpoint_requests:0,accepted_native_reexecutions:0,new_native_actions:0}});
 const rawFrames=[["scope.json",I.baseline.scope],["PROJECT_CLOSURE.json",I.baseline.project],["FULL_TYPE_INVENTORY.json",I.baseline.types],["CONTROL_REVIEW_CONTRACT.json",I.baseline.contract]].map(([path,before])=>({path,before,after:files[path],before_pin:pin(before),after_pin:pin(files[path]),inverse_rule:"Replace the complete after text with the complete before text."}));
 files["METADATA_DELTA.json"]=json({schema:"p196-affine-four-remaining-metadata-delta-v1",frames:rawFrames,complete_raw_forward_inverse:true,unchanged_role_files:Object.entries(S.roles).filter(([k])=>!["controller","project_closure"].includes(k)).map(([role,p])=>({role,...p})),old_project_nodes_unchanged:true,old_original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",raw_source_audit_layout_note:"Actual source and audit bytes are copied from each selected pair. Full types use the existing trim semantics; no parser weakening or false raw-layout equality."});
 files["READINESS.json"]=json({schema:"p196-affine-four-remaining-readiness-v1",status:"SOURCE_AND_INACTIVE_CONTROLS_PREPARED_REVIEWS_PENDING",source_snapshot:null,source_api_reviews_complete:true,root_control_review:null,independent_control_review:null,original_custody_ready:true,original_restoration_unchanged:true,counts:C.counts,activation_branch:C.activation_branch,activation_performed:false,new_native_actions:0,accepted_module_reexecution:0,original_endpoint_requests:0,workflow_template_byte_identical:true,workflow_display_labels:"Historical labels retained; selected runtime counts are4/full8/12."});
 files["CHECKPOINT.md"]="# Four remaining modules / eight complete endpoints\n\nThe selected order is NineFourteenTenTwo (1), TenTwelve (4), FourEleven repair (1), then Source35 syntax repair (2). The first three were unattempted in original51943046501. Its accepted ThirteenEighteen 和 ThirteenSeven modules are excluded, as are NineTwo 和 every older accepted target. Source35's repaired source is copied from21c60 with genuine c674 source review; no source bytes are edited by this packet.\n\nThe five original import-only modules, their preserved object custody, the original provider 和 additional restorer are unchanged. All strict stage methods, resource limits, axiom parser 和 same-object replay logic remain exact. The collector changes only its audit index range. The complete18 controller substitutions/inverse 和 all35 code regions are published. Workflow bytes stay exact; historical display labels do not select targets.\n\nScope is UNFROZEN. The actual immutable core must receive independent current controls 和 Root's review before Root's activation. No ref, native proof process, accepted proof replay, original endpoint, or binary intake occurs during preparation.\n\nThe base"+C.base+" preserves original partial evidencebed5, exact Source35 correction 和 the separate unreviewed FiveTwo canonical-chain draft. That draft is not selected here.\n";
 files["AUTHOR_CHECKS.json"]=json({schema:"p196-affine-four-remaining-author-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,scope:"Exact source/API pins, current complete imported types, bounded control delta and metadata comparison against the previously executed engine.",native_execution:false,independent_control_approval:false,original_endpoint_requests:0});
 const manifest={schema:"p196-affine-four-remaining-preparation-manifest-v1",status:"INACTIVE_PREPARATION_CURRENT_CONTROL_REVIEWS_PENDING",source_snapshot:null,reviewed_commit:null,parent_commit:C.base,parent_tree:C.base_tree,additional_parent_commits:C.additional_parents,reviewed_engine:C.baseline_core,baseline_control_review:baselinePeer,preparation_branch:null,activation_branch:C.activation_branch,prefix:C.prefix,counts:C.counts,target_descriptor_sha256:S.descriptor,controller_patches:S.controllerPatches.length,workflow_patches:0,complete_callable_regions:32,unchanged_callable_regions:27,exact_nested_closures:2,changed_callable_regions:S.changedCallables,source_api_reviews:S.targets.map(t=>t.original_source_review),roles:S.roles,original_objects_inherited:true,new_original_grafts:0,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",genuine_current_control_reviews:null,active_workflow_written:false,files:Object.fromEntries(Object.entries(files).map(([n,t])=>[n,pin(t)])),historical_unselected_preparation_inputs:["preparation/build_six_twelve_successor.js","preparation/build_carry_identity_retry.js","CARRY_RETRY_SOURCE_DELTA.json"],selected_preparation_builder:"preparation/build_four_remaining.js"};
 files["PREPARATION_MANIFEST.json"]=json(manifest);
 return {config:C,files,checks,targets:S.targets,types:S.types,scope:S.scope,project:S.project,descriptor:S.descriptor,roles:S.roles,contract:S.contract,controllerPatches:S.controllerPatches,workflowPatches:[],functionBindings:S.functionBindings,changedCallables:S.changedCallables,manifest,metadataFrames:rawFrames};
}
function buildFourRemainingPreparation(I,U,G){return finishFourRemainingMetadata(buildFourRemainingEngine(buildFourRemainingSources(I,U,G),I,U,G,pythonRegions),I,U,G);}
