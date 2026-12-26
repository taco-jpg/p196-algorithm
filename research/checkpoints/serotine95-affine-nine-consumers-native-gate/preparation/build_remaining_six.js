function buildRemainingSixSources(I,U,G){
 const C=I.config,files={},checks=[];
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=t=>{const b=U.utf8encode(t),s=G.gitCreate(b.length);G.update(s,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(s)};};
 const auth=(x,name)=>{need(name+"_text",typeof x?.content==="string");const p=pin(x.content);need(name+"_git",p.git_blob===x.sha);return p;};
 const expected=["ElevenFourteenTenIncomingObstruction","FifteenTwoSevenAffineIncomingProfile","TwoFourSevenAffineIncomingProfile","ThreeFourFourIncomingObstruction","TenTwelveElevenNineIncomingProfile","FourElevenThirteenAffineIncomingProfile"];
 const targets=[],modules=[];
 need("fixed_counts",eq(C.counts,{new_modules:6,full_endpoints:11,native_stages:18,old_modules:5}));
 need("six_actual_source_sets",I.targets.length===6);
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
 need("eleven_endpoints",targets.reduce((n,t)=>n+t.endpoints.length,0)===11);
 need("fixed_endpoint_partition",eq(targets.map(t=>t.endpoints.length),[1,2,1,2,4,1]));
 for(let i=0;i<targets.length;i++)need("actual_selected_pair_"+i,targets[i].module===C.selected_origins[i].module&&targets[i].source_origin_commit===C.selected_origins[i].pair&&targets[i].audit_origin_commit===C.selected_origins[i].pair&&targets[i].original_source_review.commit===C.selected_origins[i].peer);
 need("all_targets_exclude_original_accepted_partition",targets.every(t=>!C.latest_original_result.partition.accepted.includes(t.module)));
 need("accepted_nine_fourteen_ten_two_excluded",targets.every(t=>!t.module.endsWith(".NineFourteenTenTwoIncomingProfile")));
 need("accepted_nine_two_excluded",targets.every(t=>!t.module.endsWith(".NineTwoSevenAffineIncomingProfile")));
 need("known_accepted_targets_excluded",targets.every(t=>!C.accepted_modules_excluded.includes(t.module)));
 need("accepted_obstructions_excluded",targets.every(t=>!t.module.endsWith(".ThirteenEighteenIncomingObstruction")&&!t.module.endsWith(".ThirteenSevenOneZeroObstruction")));
 const types={schema:JSON.parse(I.baseline.types).schema,new_module_count:6,new_endpoint_count:11,modules};
 const scope=JSON.parse(I.baseline.scope);Object.assign(scope,{schema:"p196-r95-affine-nine-consumers-fixed-six-scope-v1",status:"UNFROZEN",activation_branch:C.activation_branch,source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets,new_module_count:6,new_endpoint_count:11,new_native_stages:18});
 const project=JSON.parse(I.baseline.project);project.new_module_count=6;project.new_endpoint_count=11;project.new_native_stages=18;project.new_modules=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(t=>t.module).concat(targets.map(t=>t.module));project.project_edges=Object.fromEntries(project.old_modules.concat(project.new_modules).map(t=>[t.module,t.imports.filter(x=>x.startsWith("P196."))]));
 need("five_original_project_nodes_unchanged",eq(project.old_modules,JSON.parse(I.baseline.project).old_modules)&&project.old_modules.length===5);
 const seen=new Set();for(const node of project.old_modules.concat(project.new_modules)){need(node.module+"_topological",node.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(node.module);}
 files["scope.json"]=json(scope);files["PROJECT_CLOSURE.json"]=json(project);files["FULL_TYPE_INVENTORY.json"]=json(types);
 const descriptor=U.sha256(U.utf8encode(stable(targets)));
 return{I,U,G,C,files,checks,need,eq,json,pin,auth,stable,targets,types,scope,project,descriptor};
}


function buildRemainingSixEngine(S,I,U,G,pythonRegions){
 const C=I.config,checks=S.checks,need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const base=I.baseline.source_control;let current=base;const patches=[];
 function patch(label,before,after){need("unique_"+label,current.split(before).length===2);current=current.replace(before,after);patches.push({label,before,after});}
 function assignment(name,value){const m=current.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?^\\]|\\{[\\s\\S]*?^\\})","m"));need("assignment_"+name,!!m);patch(name,m[0],name+"="+JSON.stringify(value,null,1));}
 patch("module_summary",'"""Inactive four remaining/new modules/full-eight successor with five original import-only modules."""','"""Inactive six remaining/new modules/full-eleven successor with five original import-only modules."""');
 assignment("EXPECTED_MODULES",S.targets.map(t=>t.module));assignment("EXPECTED_ENDPOINTS",S.targets.flatMap(t=>t.endpoints));
 patch("target_descriptor",'TARGET_DESCRIPTOR_SHA="'+JSON.parse(I.baseline.contract).target_descriptor_sha256+'"','TARGET_DESCRIPTOR_SHA="'+S.descriptor+'"');
 const oldInput=JSON.parse(current.match(/^INPUT_PINS=(\{[\s\S]*?^\})/m)[1]),newInput=clone(oldInput);
 for(const n of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const p=pin(S.files[n]);newInput[n]={bytes:p.bytes,sha256:p.sha256};}
 need("all_other_input_pins_exact",Object.keys(oldInput).filter(k=>!["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"].includes(k)).every(k=>same(oldInput[k],newInput[k])));
 assignment("INPUT_PINS",newInput);
 const oldReviews=JSON.parse(I.baseline.scope).targets.map(t=>t.original_source_review.local_file);
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
  const a=JSON.parse(current.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?^\\])","m"))[1]),at=a.findIndex(x=>oldReviews.includes(x));
  need(name+"_four_original_reviews",at>=0&&a.filter(x=>oldReviews.includes(x)).length===4);
  need(name+"_contiguous_review_slice",same(a.slice(at,at+4),oldReviews));
  a.splice(at,4,...S.targets.map(t=>t.original_source_review.local_file));assignment(name,a);
 }
 patch("scope_schema",'"p196-r95-affine-nine-consumers-fixed-four-scope-v1"','"p196-r95-affine-nine-consumers-fixed-six-scope-v1"');
 patch("scope_cardinality",'    assert scope["new_module_count"]==4 and scope["new_endpoint_count"]==8\n    assert scope["old_module_count"]==5 and scope["new_native_stages"]==12','    assert scope["new_module_count"]==6 and scope["new_endpoint_count"]==11\n    assert scope["old_module_count"]==5 and scope["new_native_stages"]==18');
 patch("review_cardinality",'    assert review["new_module_count"]==4 and review["new_endpoint_count"]==8\n    assert review["old_module_count"]==5 and review["new_native_stages"]==12','    assert review["new_module_count"]==6 and review["new_endpoint_count"]==11\n    assert review["old_module_count"]==5 and review["new_native_stages"]==18');
 patch("project_cardinality",'    assert project["old_module_count"]==5 and project["new_module_count"]==4\n    assert project["new_endpoint_count"]==8 and project["new_native_stages"]==12','    assert project["old_module_count"]==5 and project["new_module_count"]==6\n    assert project["new_endpoint_count"]==11 and project["new_native_stages"]==18');
 patch("accepted_receipt_cardinality",'        assert len(self.receipts)==12 and len(self.accepted)==4','        assert len(self.receipts)==18 and len(self.accepted)==6');
 patch("accepted_summary_cardinality",'            "modules":self.accepted,"endpoint_count":8,"explicit_imported_types":8,\n            "strict_compilations":4,"official_same_object_replays":4,"native_processes":12,','            "modules":self.accepted,"endpoint_count":11,"explicit_imported_types":11,\n            "strict_compilations":6,"official_same_object_replays":6,"native_processes":18,');
 patch("collected_audit_cardinality",'    for index in range(1,5):','    for index in range(1,7):');
 need("exact14_literal_binding_patches",patches.length===14);
 let inverse=current;for(const p of [...patches].reverse()){need("inverse_unique_"+p.label,inverse.split(p.after).length===2);inverse=inverse.replace(p.after,p.before);}need("whole_controller_inverse",inverse===base);
 const a=pythonRegions(base),b=pythonRegions(current);
 need("all35_region_identities",a.length===35&&b.length===35&&same(a.map(x=>[x.name,x.kind]),b.map(x=>[x.name,x.kind])));
 const regions=a.map((x,i)=>{let restored=b[i].body;const labels=[];for(const p of [...patches].reverse()){if(restored.includes(p.after)){need("region_inverse_unique_"+x.name+"_"+p.label,restored.split(p.after).length===2);restored=restored.replace(p.after,p.before);labels.push(p.label);}}need("whole_region_inverse_"+x.name,restored===x.body);return{name:x.name,kind:x.kind,before:pin(x.body),after:pin(b[i].body),byte_identical:x.body===b[i].body,applied_literal_inverse_labels:labels,complete_inverse_exact:restored===x.body};});
 const closures=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"],callables=regions.filter(r=>r.kind==="def"&&!closures.includes(r.name));
 const changed=callables.filter(r=>!r.byte_identical).map(r=>r.name);
 need("exact_five_changed_count_regions",same(changed,["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]));
 need("27_of32_callables_exact",callables.length===32&&callables.filter(r=>r.byte_identical).length===27);
 need("both_nested_closures_exact",closures.every(n=>regions.find(r=>r.name===n).byte_identical));
 need("six_native_methods_and_restoration_exact",["NativeGate.__init__","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","restore_original_imports","prepare","native_limits","child_limits","observed_axioms","review_bytes"].every(n=>regions.find(r=>r.name===n).byte_identical));
 let workflow=I.baseline.workflow;const wp=[];
 for(const [label,before,after]of[
 ["display_name","Verify Serotine95 four remaining and new affine consumers with eight complete endpoints","Verify Serotine95 six remaining and new affine consumers with eleven complete endpoints"],
 ["display_preflight","Check four reviewed modules, eight endpoints and five original imports","Check six reviewed modules, eleven endpoints and five original imports"],
 ["display_native","Four strict compiles, official same-object replays and eight-type imported audits","Six strict compiles, official same-object replays and eleven-type imported audits"]]){
  need("unique_workflow_"+label,workflow.split(before).length===2);workflow=workflow.replace(before,after);wp.push({label,before,after});
 }
 let wi=workflow;for(const p of [...wp].reverse()){need("inverse_workflow_"+p.label,wi.split(p.after).length===2);wi=wi.replace(p.after,p.before);}need("whole_workflow_inverse",wi===I.baseline.workflow);
 need("unchanged_strict_flags_caps",current.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&current.includes("CAP=8*1024**3")&&current.includes("BUDGET=1200"));
 need("exact6_6_18_full11_receipt",current.includes('"strict_compilations":6,"official_same_object_replays":6,"native_processes":18')&&current.includes('"endpoint_count":11,"explicit_imported_types":11'));
 const contract=clone(JSON.parse(I.baseline.contract)),roles=clone(contract.roles);
 roles.controller={...roles.controller,...pin(current)};roles.project_closure={...roles.project_closure,...pin(S.files["PROJECT_CLOSURE.json"])};roles.workflow={...roles.workflow,...pin(workflow)};
 Object.assign(contract,{reviewed_commit:null,source_snapshot:null,target_descriptor_sha256:S.descriptor,roles,new_module_count:6,new_endpoint_count:11,new_native_stages:18,old_module_count:5});
 const dir=new Map(I.baselineDirectory.filter(x=>x.type==="file").map(x=>[x.name,x]));
 for(const [role,p]of Object.entries(roles)){if(["controller","project_closure","workflow"].includes(role))continue;const m=dir.get(p.path.split("/").pop());need("unchanged_role_metadata_"+role,m?.sha===p.git_blob&&m.size===p.bytes);}
 const pr=JSON.parse(I.baselinePeer.content);need("genuine_baseline_peer",pin(I.baselinePeer.content).git_blob===I.baselinePeer.sha&&pr.reviewed_commit===C.baseline_core&&pr.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&pr.checks_failed===0&&pr.blockers.length===0);
 S.files["prepare_affine_nine_consumers_gate.py"]=current;S.files["research-serotine95-affine-nine-consumers.yml.txt"]=workflow;S.files["CONTROL_REVIEW_CONTRACT.json"]=json(contract);
 S.files["CONTROL_DELTA.json"]=json({schema:"p196-remaining-six-control-delta-v1",baseline_core:C.baseline_core,baseline_final:C.baseline_final,controller:{path:C.prefix+"/prepare_affine_nine_consumers_gate.py",before:pin(base),after:pin(current),substitutions:patches,whole_forward_inverse:true},workflow:{path:C.prefix+"/research-serotine95-affine-nine-consumers.yml.txt",before:pin(I.baseline.workflow),after:pin(workflow),substitutions:wp,whole_forward_inverse:true,commands_and_resources_identical:true},change_scope:"Fourteen complete literal substitutions bind the six selected modules, full eleven types, six genuine source reports and 6/11/18 cardinality. Three workflow labels reflect those counts; all workflow commands, strict parsers, resources, restoration and native stage methods remain exact."});
 S.files["FUNCTION_BINDINGS.json"]=json({schema:"p196-remaining-six-function-bindings-v1",baseline_commit:C.baseline_core,total_regions:35,non_nested_callables:32,unchanged_non_nested_callables:27,exact_nested_closures:2,changed_non_nested_callables:changed,regions});
 Object.assign(S,{roles,contract,controllerPatches:patches,workflowPatches:wp,functionBindings:regions,changedCallables:changed});
 return S;
}

function finishRemainingSixMetadata(S,I,U,G){
 const C=I.config,files=S.files,checks=S.checks,json=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const oldProject=JSON.parse(I.baseline.project),oldScope=JSON.parse(I.baseline.scope),oldContract=JSON.parse(I.baseline.contract),original=JSON.parse(I.originalAcceptance);
 const baselinePeer={commit:I.baselinePeer.commit,path:I.baselinePeer.path,...pin(I.baselinePeer.content)};
 need("same_five_original_modules",same(oldProject.old_modules,S.project.old_modules)&&S.project.old_modules.length===5);
 need("same_standard_modules",same(oldProject.standard_modules,S.project.standard_modules));
 need("same_five_original_control_roles",Object.keys(S.roles).filter(k=>!["controller","project_closure","workflow"].includes(k)).every(k=>same(S.roles[k],oldContract.roles[k])));
 need("accepted_prior_targets_excluded",S.targets.every(t=>!original.partition.accepted.includes(t.module)));
 need("exact_current_new_order",same(S.targets.map(t=>t.module),C.selected_origins.map(t=>t.module)));
 need("six_actual_paired_origins",S.targets.every((t,i)=>t.source_origin_commit===C.selected_origins[i].pair&&t.audit_origin_commit===C.selected_origins[i].pair));
 need("all_actual_current_source_peers",S.targets.every((t,i)=>t.original_source_review.commit===C.selected_origins[i].peer));
 need("eleven_complete_type_bindings",S.types.modules.reduce((n,m)=>n+m.endpoints.length,0)===11);
 need("core_unfrozen_unapproved",S.scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S.scope[k]===null)&&S.contract.reviewed_commit===null&&S.contract.source_snapshot===null);
 need("latest_original_receipt_pin",["bytes","sha256","git_blob"].every(k=>pin(I.originalAcceptance)[k]===C.latest_original_result[k]));
 need("latest_original_partial_acceptance",original.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&original.accepted_module_count===2&&original.accepted_endpoint_count===4&&original.native_stage_count===7&&original.checks_failed===0);
 need("latest_accepted_eleven_zero_one",same(original.partition.accepted,["P196.Actual196NongrowthAdjacency.ElevenFourteenZeroIncomingObstruction","P196.Actual196NongrowthAdjacency.ElevenFourteenOneIncomingObstruction"]));
 need("latest_failed_fifteen",same(original.partition.failed,["P196.Actual196NongrowthAdjacency.FifteenTwoSevenAffineIncomingProfile"]));
 need("latest_unattempted_three_four",same(original.partition.unattempted,["P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction"]));
 need("accepted_module_reexecution_excluded",S.targets.every(t=>!C.accepted_modules_excluded.includes(t.module)));
 for(const [n,t]of Object.entries({"prepare_affine_nine_consumers_gate.py":I.baseline.source_control,"research-serotine95-affine-nine-consumers.yml.txt":I.baseline.workflow,"COMBINED_CONTROL_REVIEW.json":I.baselinePeer.content}))files["remaining-six-baseline/"+n]=t;
 files["baseline-original-eleven-partial.json"]=I.originalAcceptance;
 files["SOURCE_API_BINDINGS.json"]=json({schema:"p196-remaining-six-source-api-bindings-v1",targets:S.targets.map((t,i)=>({module:t.module,source:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},genuine_source_review:t.original_source_review,endpoints:t.endpoints,imports:t.imports,source_and_audit_unedited:true,raw_types_equal:same(S.types.modules[i].raw_public_types,S.types.modules[i].raw_expanded_types),native_status:"SELECTED_SOURCE_NATIVE_PENDING"})),counts:C.counts,source_math_reproved:false});
 files["BASELINE_BINDINGS.json"]=json({schema:"p196-remaining-six-baseline-v1",base_commit:C.base,base_tree:C.base_tree,baseline_metadata_commit:C.baseline_metadata_commit,reviewed_engine:C.baseline_core,complete_baseline:C.baseline_final,genuine_control_baseline:baselinePeer,controller:{commit:C.baseline_core,path:C.prefix+"/prepare_affine_nine_consumers_gate.py",...pin(I.baseline.source_control)},workflow:{commit:C.baseline_core,path:C.prefix+"/research-serotine95-affine-nine-consumers.yml.txt",...pin(I.baseline.workflow)},baseline_roles:oldContract.roles,baseline_metadata_checks:I.baselineMetadataChecks,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",latest_original_result:C.latest_original_result,new_native_actions:0,accepted_native_reexecutions:0,original_endpoint_requests:0});
 files["NATIVE_ATTEMPT_LINEAGE.json"]=json({schema:"p196-remaining-six-native-lineage-v1",prior:C.latest_original_result,successor:{target_order:S.targets.map(t=>t.module),counts:C.counts,all_new_paired_sources:S.targets.map(t=>({module:t.module,source_commit:t.source_origin_commit,source_review:t.original_source_review})),known_accepted_targets_excluded:C.accepted_modules_excluded,prior_incomplete_targets_selected:original.partition.failed.concat(original.partition.unattempted).filter(m=>S.targets.some(t=>t.module===m)),prior_incomplete_targets_not_selected:original.partition.failed.concat(original.partition.unattempted).filter(m=>!S.targets.some(t=>t.module===m)),old_import_only_modules:S.project.old_modules.map(x=>x.module),new_native_actions:0,accepted_native_reexecutions:0,original_endpoint_requests:0},claim_boundary:"Six pending modules are selected in the fixed order. The original ElevenZero/ElevenOne full-four acceptance, Fifteen lint failure and ThreeFour unattempted partition remain exact. Accepted proofs are excluded; this preparation performs no native or original operation."});
 const frames=[["scope.json",I.baseline.scope],["PROJECT_CLOSURE.json",I.baseline.project],["FULL_TYPE_INVENTORY.json",I.baseline.types],["CONTROL_REVIEW_CONTRACT.json",I.baseline.contract]].map(([path,before])=>({path,before,after:files[path],before_pin:pin(before),after_pin:pin(files[path]),inverse_rule:"Replace complete after text with complete before text."}));
 files["METADATA_DELTA.json"]=json({schema:"p196-remaining-six-metadata-delta-v1",baseline_metadata_commit:C.baseline_metadata_commit,frames,complete_raw_forward_inverse:true,old_project_nodes_unchanged:true,new_public_types_exact_to_actual_source_and_audit:true,original_grafts_unchanged:true,source_audit_layout:"Exact current paired copies; existing trim semantics retained, complete raw types recorded."});
 files["READINESS.json"]=json({schema:"p196-remaining-six-readiness-v1",status:"SOURCE_AND_INACTIVE_CONTROLS_PREPARED_REVIEWS_PENDING",source_snapshot:null,source_api_reviews_complete:true,root_control_review:null,independent_control_review:null,original_custody_ready:true,original_restoration_unchanged:true,counts:C.counts,activation_branch:C.activation_branch,activation_performed:false,new_native_actions:0,accepted_native_reexecutions:0,original_endpoint_requests:0,workflow_commands_and_resources_identical:true,workflow_label_substitutions:3});
 files["CHECKPOINT.md"]=I.checkpointText;
 files["AUTHOR_CHECKS.json"]=json({schema:"p196-remaining-six-author-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,native_execution:false,independent_control_approval:false,original_endpoint_requests:0});
 const manifest={schema:"p196-remaining-six-preparation-manifest-v1",status:"INACTIVE_PREPARATION_CURRENT_CONTROL_REVIEWS_PENDING",source_snapshot:null,reviewed_commit:null,parent_commit:C.base,parent_tree:C.base_tree,additional_parent_commits:C.additional_parents,baseline_metadata_commit:C.baseline_metadata_commit,reviewed_engine:C.baseline_core,baseline_control_review:baselinePeer,preparation_branch:null,activation_branch:C.activation_branch,prefix:C.prefix,counts:C.counts,target_descriptor_sha256:S.descriptor,controller_patches:S.controllerPatches.length,workflow_patches:S.workflowPatches.length,complete_callable_regions:32,unchanged_callable_regions:27,exact_nested_closures:2,changed_callable_regions:S.changedCallables,source_api_reviews:S.targets.map(t=>t.original_source_review),roles:S.roles,original_objects_inherited:true,new_original_grafts:0,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",genuine_current_control_reviews:null,active_workflow_written:false,files:Object.fromEntries(Object.entries(files).map(([n,t])=>[n,pin(t)])),selected_preparation_builder:"preparation/build_remaining_six.js",historical_unselected_preparation_inputs:["preparation/build_new_four_profiles.js","preparation/NEW_FOUR_PROFILES_INPUTS.json","preparation/build_four_stack_last.js","preparation/FOUR_STACK_LAST_INPUTS.json","preparation/build_remaining_four.js","preparation/REMAINING_FOUR_INPUTS.json"]};
 files["PREPARATION_MANIFEST.json"]=json(manifest);
 return{config:C,files,checks,targets:S.targets,types:S.types,scope:S.scope,project:S.project,descriptor:S.descriptor,roles:S.roles,contract:S.contract,controllerPatches:S.controllerPatches,workflowPatches:S.workflowPatches,functionBindings:S.functionBindings,changedCallables:S.changedCallables,manifest,metadataFrames:frames};
}
function finalizeRemainingSix(O,I,builderSource,U,G){
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const files={...O.files,"preparation/build_remaining_six.js":builderSource,"preparation/REMAINING_SIX_INPUTS.json":JSON.stringify(I,null,2)+"\n"};
 const m=JSON.parse(files["PREPARATION_MANIFEST.json"]);
 for(const k of ["METADATA_DELTA.json","PREPARATION_MANIFEST.json","PUBLICATION_READBACK.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"])delete m.files[k];
 for(const n of ["preparation/build_remaining_six.js","preparation/REMAINING_SIX_INPUTS.json"])m.files[n]=pin(files[n]);
 m.dependency_invariant={old_import_count:5,new_original_grafts:0,new_original_payload_reads:0,all_original_restore_role_pins_unchanged:true};
 m.metadata_before_snapshot=I.config.baseline_metadata_commit;
 files["PREPARATION_MANIFEST.json"]=JSON.stringify(m,null,2)+"\n";
 const meta=JSON.parse(files["METADATA_DELTA.json"]);
 meta.frames.push({path:"PREPARATION_MANIFEST.json",before:I.baseline_manifest,after:files["PREPARATION_MANIFEST.json"],before_pin:pin(I.baseline_manifest),after_pin:pin(files["PREPARATION_MANIFEST.json"]),inverse_rule:"Replace the complete after text with the complete before text."});
 meta.baseline_metadata_commit=I.config.baseline_metadata_commit;
 files["METADATA_DELTA.json"]=JSON.stringify(meta,null,2)+"\n";
 return files;
}