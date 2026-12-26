function buildFourStackLastSources(I,U,G){
 const C=I.config,files={},checks=[];
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=t=>{const b=U.utf8encode(t),s=G.gitCreate(b.length);G.update(s,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(s)};};
 const auth=(x,name)=>{need(name+"_text",typeof x?.content==="string");const p=pin(x.content);need(name+"_git",p.git_blob===x.sha);return p;};
 const expected=["Source35FifthColumnConstraint","TwoFourSevenAffineIncomingProfile","TenTwelveElevenNineIncomingProfile","FourElevenThirteenAffineIncomingProfile"];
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
 need("eight_endpoints",targets.reduce((n,t)=>n+t.endpoints.length,0)===8);
 need("fixed_endpoint_partition",eq(targets.map(t=>t.endpoints.length),[2,1,4,1]));
 need("repaired_ten_twelve_third",targets[2].source_origin_commit==="ef519142772cfec434797d57b40eb7aa8d69d57c"&&targets[2].audit_origin_commit==="ef519142772cfec434797d57b40eb7aa8d69d57c");
 need("two_four_seven_second_unchanged",targets[1].source_origin_commit==="d682f0ec4dc6b93aa1f4e954311b7363194cf15e"&&targets[1].audit_origin_commit==="d682f0ec4dc6b93aa1f4e954311b7363194cf15e");
 need("source35_first_unchanged",targets[0].source_origin_commit==="21c60b6f3b216a272de3ad28dba026d63478ea8e"&&targets[0].audit_origin_commit==="21c60b6f3b216a272de3ad28dba026d63478ea8e");
 need("bounded_four_eleven_last",targets[3].source_origin_commit==="d5f1bf2844ced004da404bc7a7055344424b0024"&&targets[3].audit_origin_commit==="d5f1bf2844ced004da404bc7a7055344424b0024");
 need("accepted_nine_fourteen_ten_two_excluded",targets.every(t=>!t.module.endsWith(".NineFourteenTenTwoIncomingProfile")));
 need("accepted_nine_two_excluded",targets.every(t=>!t.module.endsWith(".NineTwoSevenAffineIncomingProfile")));
 need("known_accepted_targets_excluded",targets.every(t=>!C.accepted_modules_excluded.includes(t.module)));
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


function buildFourStackLastEngine(S,I,U,G,pythonRegions){
 const C=I.config,checks=S.checks,need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const base=I.baseline.source_control;let current=base;const patches=[];
 function patch(label,before,after){need("unique_"+label,current.split(before).length===2);current=current.replace(before,after);patches.push({label,before,after});}
 function assignment(name,value){const m=current.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?^\\]|\\{[\\s\\S]*?^\\})","m"));need("assignment_"+name,!!m);patch(name,m[0],name+"="+JSON.stringify(value,null,1));}
 assignment("EXPECTED_MODULES",S.targets.map(t=>t.module));
 assignment("EXPECTED_ENDPOINTS",S.targets.flatMap(t=>t.endpoints));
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
 need("exact_six_binding_patches",patches.length===6);
 let inverse=current;for(const p of [...patches].reverse()){need("inverse_unique_"+p.label,inverse.split(p.after).length===2);inverse=inverse.replace(p.after,p.before);}need("whole_controller_inverse",inverse===base);
 const a=pythonRegions(base),b=pythonRegions(current);
 need("all35_region_identities",a.length===35&&b.length===35&&same(a.map(x=>[x.name,x.kind]),b.map(x=>[x.name,x.kind])));
 const regions=a.map((x,i)=>({name:x.name,kind:x.kind,before:pin(x.body),after:pin(b[i].body),byte_identical:x.body===b[i].body}));
 for(const r of regions)need("unchanged_whole_region_"+r.name,r.byte_identical);
 need("all32_callables_and_both_closures_exact",regions.every(x=>x.byte_identical));
 const workflowRole=JSON.parse(I.baseline.contract).roles.workflow;
 need("unchanged_workflow_role_pin",same(pin(I.baseline.workflow),{bytes:workflowRole.bytes,sha256:workflowRole.sha256,git_blob:workflowRole.git_blob}));
 need("unchanged_strict_flags_caps",current.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&current.includes("CAP=8*1024**3")&&current.includes("BUDGET=1200"));
 need("exact4_4_12_full8_receipt",current.includes('"strict_compilations":4,"official_same_object_replays":4,"native_processes":12')&&current.includes('"endpoint_count":8,"explicit_imported_types":8'));
 const contract=clone(JSON.parse(I.baseline.contract)),roles=clone(contract.roles);
 roles.controller={...roles.controller,...pin(current)};roles.project_closure={...roles.project_closure,...pin(S.files["PROJECT_CLOSURE.json"])};
 Object.assign(contract,{reviewed_commit:null,source_snapshot:null,target_descriptor_sha256:S.descriptor,roles});
 need("unchanged_fixed_counts",contract.new_module_count===4&&contract.new_endpoint_count===8&&contract.new_native_stages===12&&contract.old_module_count===5);
 const dir=new Map(I.baselineDirectory.filter(x=>x.type==="file").map(x=>[x.name,x]));
 for(const [role,p]of Object.entries(roles)){if(["controller","project_closure"].includes(role))continue;const m=dir.get(p.path.split("/").pop());need("unchanged_role_metadata_"+role,m?.sha===p.git_blob&&m.size===p.bytes);}
 const pr=JSON.parse(I.baselinePeer.content);need("genuine_baseline_peer",pin(I.baselinePeer.content).git_blob===I.baselinePeer.sha&&pr.reviewed_commit===C.baseline_core&&pr.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&pr.checks_failed===0&&pr.blockers.length===0);
 S.files["prepare_affine_nine_consumers_gate.py"]=current;S.files["research-serotine95-affine-nine-consumers.yml.txt"]=I.baseline.workflow;S.files["CONTROL_REVIEW_CONTRACT.json"]=json(contract);
 S.files["CONTROL_DELTA.json"]=json({schema:"p196-four-stack-last-control-delta-v1",baseline_core:C.baseline_core,baseline_final:C.baseline_final,controller:{path:C.prefix+"/prepare_affine_nine_consumers_gate.py",before:pin(base),after:pin(current),substitutions:patches,whole_forward_inverse:true},workflow:{path:C.prefix+"/research-serotine95-affine-nine-consumers.yml.txt",before:pin(I.baseline.workflow),after:pin(I.baseline.workflow),substitutions:[],whole_forward_inverse:true,byte_identical:true},change_scope:"Exactly six static binding regions: target order, endpoint order, descriptor, the two derived input pins, and the two source-review file lists. Every function/class/closure, parser, resource, restoration and workflow body is byte-identical."});
 S.files["FUNCTION_BINDINGS.json"]=json({schema:"p196-four-stack-last-function-bindings-v1",baseline_commit:C.baseline_core,total_regions:35,non_nested_callables:32,unchanged_non_nested_callables:32,exact_nested_closures:2,changed_non_nested_callables:[],regions});
 S.roles=roles;S.contract=contract;S.controllerPatches=patches;S.workflowPatches=[];S.functionBindings=regions;S.changedCallables=[];
 return S;
}

function finishFourStackLastMetadata(S,I,U,G){
 const C=I.config,files=S.files,checks=S.checks,json=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const oldProject=JSON.parse(I.baseline.project),oldScope=JSON.parse(I.baseline.scope),oldContract=JSON.parse(I.baseline.contract),original=JSON.parse(I.originalAcceptance),baselinePeer={commit:I.baselinePeer.commit,path:I.baselinePeer.path,...pin(I.baselinePeer.content)};
 need("same_five_original_modules",same(oldProject.old_modules,S.project.old_modules)&&S.project.old_modules.length===5);
 need("same_standard_modules",same(oldProject.standard_modules,S.project.standard_modules));
 need("same_six_other_control_roles",Object.keys(S.roles).filter(k=>!["controller","project_closure"].includes(k)).every(k=>same(S.roles[k],oldContract.roles[k])));
 need("same_selected_module_set",same(oldScope.targets.map(t=>t.module).sort(),S.targets.map(t=>t.module).sort()));
 need("exact_current_order",same(S.targets.map(t=>t.module.split(".").pop()),["Source35FifthColumnConstraint","TwoFourSevenAffineIncomingProfile","TenTwelveElevenNineIncomingProfile","FourElevenThirteenAffineIncomingProfile"]));
 need("three_other_pairs_and_reviews_exact",S.targets.slice(0,3).every(t=>{const b=oldScope.targets.find(x=>x.module===t.module);return["source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","audit_origin_commit","audit_origin_path","audit_bytes","audit_sha256","audit_git_blob"].every(k=>same(b[k],t[k]))&&same(b.original_source_review,t.original_source_review);}));
 need("same_complete_public_types",S.types.modules.every(m=>{const b=JSON.parse(I.baseline.types).modules.find(x=>x.module===m.module);return same(b,m);}));
 need("source_repair_genuine_current",S.targets[3].source_origin_commit===C.source_repair.pair&&S.targets[3].audit_origin_commit===C.source_repair.pair&&S.targets[3].original_source_review.commit===I.targets[3].peer.commit);
 need("core_unfrozen_unapproved",S.scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S.scope[k]===null)&&S.contract.reviewed_commit===null&&S.contract.source_snapshot===null);
 need("latest_original_receipt_pin",["bytes","sha256","git_blob"].every(k=>pin(I.originalAcceptance)[k]===C.latest_original_result[k]));
 need("latest_original_zero_acceptance",original.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&original.accepted_module_count===0&&original.accepted_endpoint_count===0&&original.checks_failed===0&&original.partition.failed.length===1&&original.partition.unattempted.length===3);
 need("last_attempt_failure_is_four_eleven",original.partition.failed[0]===S.targets[3].module);
 need("accepted_module_reexecution_excluded",S.targets.every(t=>!C.accepted_modules_excluded.includes(t.module)));
 need("repair_whole_delta_preserved",I.sourceRepairDelta===JSON.stringify(JSON.parse(I.sourceRepairDelta),null,2)+"\n"&&pin(I.sourceRepairDelta).git_blob===C.source_repair.delta_pin.git_blob);
 for(const [n,t]of Object.entries({"prepare_affine_nine_consumers_gate.py":I.baseline.source_control,"research-serotine95-affine-nine-consumers.yml.txt":I.baseline.workflow,"COMBINED_CONTROL_REVIEW.json":I.baselinePeer.content}))files["stack-last-baseline/"+n]=t;
 files["baseline-original-four-stack-failure.json"]=I.originalAcceptance;
 files["STACK_REPAIR_SOURCE_DELTA.json"]=I.sourceRepairDelta;
 files["SOURCE_API_BINDINGS.json"]=json({schema:"p196-four-stack-last-source-api-bindings-v1",targets:S.targets.map((t,i)=>({module:t.module,source:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},genuine_source_review:t.original_source_review,endpoints:t.endpoints,imports:t.imports,source_and_audit_unedited:true,full_public_types_unchanged_from_prior_attempt:true,raw_types_equal:same(S.types.modules[i].raw_public_types,S.types.modules[i].raw_expanded_types),native_status:i===3?"BOUNDED_PRIVATE_PROOF_REPAIR_CANDIDATE_NATIVE_PENDING":"UNCHANGED_CURRENT_SOURCE_UNATTEMPTED"})),counts:C.counts,source_math_reproved:false});
 files["BASELINE_BINDINGS.json"]=json({schema:"p196-four-stack-last-baseline-v1",base_commit:C.base,base_tree:C.base_tree,baseline_metadata_commit:C.baseline_metadata_commit,reviewed_engine:C.baseline_core,complete_baseline:C.baseline_final,genuine_control_baseline:baselinePeer,controller:{commit:C.baseline_core,path:C.prefix+"/prepare_affine_nine_consumers_gate.py",...pin(I.baseline.source_control)},workflow:{commit:C.baseline_core,path:C.prefix+"/research-serotine95-affine-nine-consumers.yml.txt",...pin(I.baseline.workflow)},baseline_roles:oldContract.roles,baseline_metadata_checks:I.baselineMetadataChecks,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",latest_original_result:C.latest_original_result,new_native_actions:0,accepted_native_reexecutions:0,original_endpoint_requests:0});
 files["NATIVE_ATTEMPT_LINEAGE.json"]=json({schema:"p196-four-stack-last-native-lineage-v1",prior:C.latest_original_result,source_repair:C.source_repair,successor:{target_order:S.targets.map(t=>t.module),counts:C.counts,three_current_unattempted_sources:S.targets.slice(0,3).map(t=>({module:t.module,source_commit:t.source_origin_commit})),repaired_four_eleven_last:{module:S.targets[3].module,source_commit:S.targets[3].source_origin_commit,source_review:S.targets[3].original_source_review},known_accepted_targets_excluded:C.accepted_modules_excluded,old_import_only_modules:S.project.old_modules.map(x=>x.module),new_native_actions:0,accepted_native_reexecutions:0,original_endpoint_requests:0},claim_boundary:"No compilation or repaired-performance success is claimed. The original stack abort is unlocalized."});
 const frames=[["scope.json",I.baseline.scope],["PROJECT_CLOSURE.json",I.baseline.project],["FULL_TYPE_INVENTORY.json",I.baseline.types],["CONTROL_REVIEW_CONTRACT.json",I.baseline.contract]].map(([path,before])=>({path,before,after:files[path],before_pin:pin(before),after_pin:pin(files[path]),inverse_rule:"Replace complete after text with complete before text."}));
 files["METADATA_DELTA.json"]=json({schema:"p196-four-stack-last-metadata-delta-v1",baseline_metadata_commit:C.baseline_metadata_commit,frames,complete_raw_forward_inverse:true,old_project_nodes_unchanged:true,complete_public_types_unchanged:true,original_grafts_unchanged:true,source_audit_layout:"Exact current paired copies; imported full types follow existing trim semantics, raw types retained."});
 files["READINESS.json"]=json({schema:"p196-four-stack-last-readiness-v1",status:"SOURCE_AND_INACTIVE_CONTROLS_PREPARED_REVIEWS_PENDING",source_snapshot:null,source_api_reviews_complete:true,root_control_review:null,independent_control_review:null,original_custody_ready:true,original_restoration_unchanged:true,counts:C.counts,activation_branch:C.activation_branch,activation_performed:false,new_native_actions:0,accepted_native_reexecutions:0,original_endpoint_requests:0,workflow_byte_identical:true});
 files["CHECKPOINT.md"]="# Reordered four / full eight: bounded FourEleven repair last\n\nThe fixed order is Source35 full2, TwoFourSeven full1, TenTwelve full4, then repaired FourEleven full1. The same four module names, eight full types, twelve native stages 和 five original import-only modules are retained. All source/audit/review copies bind actual current immutable pairs. No accepted target is selected.\n\nOriginal51954599905 failed only first FourEleven compilation with an unlocalized stack abort, returncode-6; zero modules were accepted 和 the other three were unattempted. The genuine saved86-check receipt at09db is retained. The new d5f1 FourEleven source changes exactly three private bounded proof endings, preserving every statement, public proof, audit 和 option. Its genuine current source report is required; no successful repair or stack-cause claim is inferred.\n\nThe controller changes only six static binding regions: module order, endpoint order, descriptor, two derived input pins 和 the two review-file lists. Every35 code region, all32 callables 和 both closures remain byte-identical. The complete workflow, strict parser/flags/caps, original restoration 和 collection behavior are unchanged. Exact6/0 forward/inverse controls 和 full metadata frames are preserved.\n\nScope is UNFROZEN. Root owns the reserved r1 CI branch 和 any activation/original acquisition. This checkpoint changes no ref, runs no Lean/checker, reads no original artifact, 和 replays no accepted proof. Genuine current root 和 independent control reviews must bind the immutable core before activation.\n";
 files["AUTHOR_CHECKS.json"]=json({schema:"p196-four-stack-last-author-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,native_execution:false,independent_control_approval:false,original_endpoint_requests:0});
 const manifest={schema:"p196-four-stack-last-preparation-manifest-v1",status:"INACTIVE_PREPARATION_CURRENT_CONTROL_REVIEWS_PENDING",source_snapshot:null,reviewed_commit:null,parent_commit:C.base,parent_tree:C.base_tree,additional_parent_commits:C.additional_parents,baseline_metadata_commit:C.baseline_metadata_commit,reviewed_engine:C.baseline_core,baseline_control_review:baselinePeer,preparation_branch:null,activation_branch:C.activation_branch,prefix:C.prefix,counts:C.counts,target_descriptor_sha256:S.descriptor,controller_patches:S.controllerPatches.length,workflow_patches:0,complete_callable_regions:32,unchanged_callable_regions:32,exact_nested_closures:2,changed_callable_regions:[],source_api_reviews:S.targets.map(t=>t.original_source_review),roles:S.roles,original_objects_inherited:true,new_original_grafts:0,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",genuine_current_control_reviews:null,active_workflow_written:false,files:Object.fromEntries(Object.entries(files).map(([n,t])=>[n,pin(t)])),selected_preparation_builder:"preparation/build_four_stack_last.js",historical_unselected_preparation_inputs:["preparation/build_remaining_four.js","preparation/REMAINING_FOUR_INPUTS.json"]};
 files["PREPARATION_MANIFEST.json"]=json(manifest);
 return{config:C,files,checks,targets:S.targets,types:S.types,scope:S.scope,project:S.project,descriptor:S.descriptor,roles:S.roles,contract:S.contract,controllerPatches:S.controllerPatches,workflowPatches:[],functionBindings:S.functionBindings,changedCallables:[],manifest,metadataFrames:frames};
}

function finalizeFourStackLast(O,I,builderSource,U,G){
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const files={...O.files,"preparation/build_four_stack_last.js":builderSource,"preparation/FOUR_STACK_LAST_INPUTS.json":JSON.stringify(I,null,2)+"\n"};
 const m=JSON.parse(files["PREPARATION_MANIFEST.json"]);
 for(const k of ["METADATA_DELTA.json","PREPARATION_MANIFEST.json","PUBLICATION_READBACK.json","CORE_READBACK_RECEIPT.json","FINAL_BINDING_DELTA.json"])delete m.files[k];
 for(const n of ["preparation/build_four_stack_last.js","preparation/FOUR_STACK_LAST_INPUTS.json"])m.files[n]=pin(files[n]);
 m.dependency_invariant={old_import_count:5,new_original_grafts:0,new_original_payload_reads:0,all_original_restore_role_pins_unchanged:true};
 m.metadata_before_snapshot=I.config.baseline_metadata_commit;
 files["PREPARATION_MANIFEST.json"]=JSON.stringify(m,null,2)+"\n";
 const meta=JSON.parse(files["METADATA_DELTA.json"]);
 meta.frames.push({path:"PREPARATION_MANIFEST.json",before:I.baseline_manifest,after:files["PREPARATION_MANIFEST.json"],before_pin:pin(I.baseline_manifest),after_pin:pin(files["PREPARATION_MANIFEST.json"]),inverse_rule:"Replace the complete after text with the complete before text."});
 meta.baseline_metadata_commit=I.config.baseline_metadata_commit;
 files["METADATA_DELTA.json"]=JSON.stringify(meta,null,2)+"\n";
 return files;
}