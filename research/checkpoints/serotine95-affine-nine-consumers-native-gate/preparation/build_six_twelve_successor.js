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


function buildSixTwelveSources(I,U,G){
 const C=I.config,files={},checks=[];
 const need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=t=>{const b=U.utf8encode(t),s=G.gitCreate(b.length);G.update(s,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(s)};};
 const auth=(x,name)=>{need(name+"_text",typeof x?.content==="string");const p=pin(x.content);need(name+"_git",p.git_blob===x.sha);return p;};
 const expected=["ThirteenEighteenIncomingObstruction","ThirteenSevenOneZeroObstruction","Source35FifthColumnConstraint","NineFourteenTenTwoIncomingProfile","TenTwelveElevenNineIncomingProfile","FourElevenThirteenAffineIncomingProfile"];
 const targets=[],modules=[];
 need("fixed_counts",eq(C.counts,{new_modules:6,full_endpoints:12,native_stages:18,old_modules:5}));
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
 need("twelve_endpoints",targets.reduce((n,t)=>n+t.endpoints.length,0)===12);
 need("accepted_nine_two_excluded",targets.every(t=>!t.module.endsWith(".NineTwoSevenAffineIncomingProfile")));
 need("repaired_four_eleven_last",targets[5].source_origin_commit==="eed93156259a9790f5a80096b176e46bd9bfc06f");
 const types={schema:JSON.parse(I.baseline.types).schema,new_module_count:6,new_endpoint_count:12,modules};
 const scope=JSON.parse(I.baseline.scope);Object.assign(scope,{status:"UNFROZEN",activation_branch:C.activation_branch,source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets,new_endpoint_count:12});
 const project=JSON.parse(I.baseline.project);project.new_endpoint_count=12;project.new_modules=targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}));project.project_order=project.old_modules.map(t=>t.module).concat(targets.map(t=>t.module));project.project_edges=Object.fromEntries(project.old_modules.concat(project.new_modules).map(t=>[t.module,t.imports.filter(x=>x.startsWith("P196."))]));
 need("five_original_project_nodes_unchanged",eq(project.old_modules,JSON.parse(I.baseline.project).old_modules)&&project.old_modules.length===5);
 const seen=new Set();for(const node of project.old_modules.concat(project.new_modules)){need(node.module+"_topological",node.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(node.module);}
 files["scope.json"]=json(scope);files["PROJECT_CLOSURE.json"]=json(project);files["FULL_TYPE_INVENTORY.json"]=json(types);
 const descriptor=U.sha256(U.utf8encode(stable(targets)));
 return{I,U,G,C,files,checks,need,eq,json,pin,auth,stable,targets,types,scope,project,descriptor};
}

function buildSixTwelveEngine(S){
 const {I,C,files,need,eq,pin,targets,descriptor}=S,B=I.baseline,patches=[],wp=[];
 let controller=B.controller,workflow=B.workflow;
 function patch(before,after,label){need(label+"_single_before",controller.split(before).length===2);patches.push({label,before,after});controller=controller.replace(before,after);}
 function assignment(name){const start=controller.indexOf(name+"=");need(name+"_assignment_found",start>=0);const open=controller[start+name.length+1],end=controller.indexOf("\n"+(open==="["?"]":"}")+"\n",start);need(name+"_assignment_complete",end>=0);return controller.slice(start,end+2);}
 patch('"""Inactive fixed six-module/full-eleven consumer gate with five original import-only modules."""','"""Inactive fixed six-module/full-twelve successor with five original import-only modules."""',"description");
 patch('BRANCH="research/serotine95-affine-nine-consumers-native-20261224"','BRANCH="'+C.activation_branch+'"',"distinct_successor_branch");
 patch(assignment("EXPECTED_MODULES"),"EXPECTED_MODULES="+JSON.stringify(targets.map(t=>t.module),null,1),"module_order");
 patch(assignment("EXPECTED_ENDPOINTS"),"EXPECTED_ENDPOINTS="+JSON.stringify(targets.flatMap(t=>t.endpoints),null,1),"endpoint_order");
 patch('TARGET_DESCRIPTOR_SHA="'+JSON.parse(B.contract).target_descriptor_sha256+'"','TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"target_descriptor");
 const block=assignment("INPUT_PINS"),pins=JSON.parse(block.slice("INPUT_PINS=".length));
 for(const n of["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const p=pin(files[n]);pins[n]={bytes:p.bytes,sha256:p.sha256};}
 patch(block,"INPUT_PINS="+JSON.stringify(pins,null,1),"input_binding_pins");
 for(const name of["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
  const before=assignment(name),a=JSON.parse(before.slice(name.length+1)),first=a.findIndex(x=>x.startsWith("reviews/")),last=a.map((x,i)=>x.startsWith("reviews/")?i:-1).filter(x=>x>=0).pop();
  need(name+"_six_contiguous_source_reviews",last-first+1===6);a.splice(first,6,...targets.map(t=>t.original_source_review.local_file));
  patch(before,name+"="+JSON.stringify(a,null,1),name+"_source_review_order");
 }
 for(const [label,before,after]of[
 ["scope_endpoint_count",'assert scope["new_module_count"]==6 and scope["new_endpoint_count"]==11','assert scope["new_module_count"]==6 and scope["new_endpoint_count"]==12'],
 ["control_endpoint_count",'assert review["new_module_count"]==6 and review["new_endpoint_count"]==11','assert review["new_module_count"]==6 and review["new_endpoint_count"]==12'],
 ["project_endpoint_count",'assert project["new_endpoint_count"]==11 and project["new_native_stages"]==18','assert project["new_endpoint_count"]==12 and project["new_native_stages"]==18'],
 ["receipt_endpoint_count",'"modules":self.accepted,"endpoint_count":11,"explicit_imported_types":11','"modules":self.accepted,"endpoint_count":12,"explicit_imported_types":12']
 ])patch(before,after,label);
 for(const [before,after]of[
 ["branches: [research/serotine95-affine-nine-consumers-native-20261224]","branches: ["+C.activation_branch+"]"],
 ["name: Verify Serotine95 six affine consumers with eleven complete endpoints","name: Verify Serotine95 six affine consumers with twelve complete endpoints"],
 ["- name: Check six reviewed modules, eleven endpoints and five original imports","- name: Check six reviewed modules, twelve endpoints and five original imports"],
 ["- name: Six strict compiles, official same-object replays and eleven-type imported audits","- name: Six strict compiles, official same-object replays and twelve-type imported audits"]
 ]){need("workflow_patch_"+wp.length,workflow.split(before).length===2);wp.push({before,after});workflow=workflow.replace(before,after);}
 let inverse=controller;for(const p of [...patches].reverse()){need(p.label+"_single_inverse",inverse.split(p.after).length===2);inverse=inverse.replace(p.after,p.before);}need("entire_controller_inverse",inverse===B.controller);
 let wi=workflow;for(const p of [...wp].reverse())wi=wi.replace(p.after,p.before);need("entire_workflow_inverse",wi===B.workflow);
 files[C.controller]=controller;files[C.workflow_template]=workflow;
 Object.assign(S,{controller,workflow,controllerPatches:patches,workflowPatches:wp});return S;
}

function bindSixTwelveEngine(S,pythonRegions){
 const {I,C,files,need,eq,json,pin}=S,B=I.baseline;
 const before=pythonRegions(B.controller),after=pythonRegions(S.controller),bm=Object.fromEntries(before.map(r=>[r.name,r]));
 need("same_python_region_inventory",eq(before.map(r=>[r.name,r.kind]),after.map(r=>[r.name,r.kind])));
 const rows=after.map(r=>({name:r.name,kind:r.kind,baseline:pin(bm[r.name].body),current:pin(r.body),byte_identical:r.body===bm[r.name].body}));
 const closures=rows.filter(r=>r.name.startsWith("NativeGate.stage.")),callables=rows.filter(r=>r.kind==="def"&&!r.name.startsWith("NativeGate.stage.")),changed=callables.filter(r=>!r.byte_identical).map(r=>r.name);
 need("only_four_count_changed_callables",eq(changed,["load_scope","bind_control_review","preflight","NativeGate.execute"]));
 need("all_32_callables_and_35_regions",callables.length===32&&rows.length===35);
 need("two_exact_nested_closures",closures.length===2&&closures.every(r=>r.byte_identical));
 for(const name of["prepare","restore_original_imports","native_limits","child_limits","observed_axioms","NativeGate.__init__","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","collect"])need(name+"_exact",rows.some(r=>r.name===name&&r.byte_identical));
 const roles=JSON.parse(B.contract).roles;
 const rolePin=name=>({path:C.prefix+"/"+name,...pin(files[name]||B.otherFiles[name])});
 const currentRoles={...roles,controller:rolePin(C.controller),workflow:rolePin(C.workflow_template),project_closure:rolePin("PROJECT_CLOSURE.json")};
 const contract=JSON.parse(B.contract);Object.assign(contract,{reviewed_commit:null,source_snapshot:null,new_endpoint_count:12,target_descriptor_sha256:S.descriptor,roles:currentRoles});
 files["CONTROL_REVIEW_CONTRACT.json"]=json(contract);
 const dir=Object.fromEntries(I.baseDirectory.map(x=>[x.name,x]));
 for(const [role,p]of Object.entries(roles)){
  if(["controller","workflow","project_closure"].includes(role))continue;
  const name=p.path.slice(C.prefix.length+1);need(role+"_unchanged_base_git",dir[name]?.sha===p.git_blob);
  if(B.otherFiles[name])need(role+"_unchanged_cached_bytes",pin(B.otherFiles[name]).sha256===p.sha256);
 }
 need("original_member_tree_unchanged",dir["original-members"]?.sha==="7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4");
 Object.assign(S,{functionBindings:rows,roles:currentRoles,contract,changedCallables:changed});return S;
}

function finishSixTwelveMetadata(S){
 const {I,C,files,checks,need,eq,json,pin,auth}=S,B=I.baseline;
 const bp=auth(I.baselinePeer,"genuine_baseline_control"),br=JSON.parse(I.baselinePeer.content);
 need("baseline_review_exact_core",br.reviewed_commit===C.baseline_core&&br.checks_failed===0&&eq(br.blockers,[])&&br.native_acceptance===false);
 need("baseline_review_required_schema",br.schema===S.contract.required_schema&&br.status===S.contract.required_status);
 need("current_contract_eight_roles",Object.keys(S.roles).length===8);
 need("actual_parent_directory_metadata_confirmed",I.baseDirectoryCommit===C.base_commit&&I.baseDirectoryMatch===true);
 need("current_scope_unfrozen",S.scope.status==="UNFROZEN"&&S.scope.source_commit===null&&S.scope.activation_base===null&&S.scope.root_control_review===null&&S.scope.independent_control_review===null);
 need("distinct_successor_branch_bound",S.scope.activation_branch===C.activation_branch&&S.controller.includes('BRANCH="'+C.activation_branch+'"')&&S.workflow.includes("branches: ["+C.activation_branch+"]"));
 need("exact_twelve_and_four_changes",S.controllerPatches.length===12&&S.workflowPatches.length===4);
 need("original_native_summary_six_six_eighteen",S.controller.includes('"strict_compilations":6,"official_same_object_replays":6,"native_processes":18'));
 const baselinePeer={commit:I.baselinePeer.commit,path:I.baselinePeer.path,...bp};
 const baseline={schema:"p196-affine-six-twelve-baseline-v1",base_commit:C.base_commit,base_tree:C.base_tree,reviewed_engine:C.baseline_core,complete_baseline:C.baseline_final,retired_native_evidence:C.retired_evidence,genuine_control_baseline:baselinePeer,controller:{commit:C.baseline_core,path:C.prefix+"/"+C.controller,...pin(B.controller)},workflow:{commit:C.baseline_core,path:C.prefix+"/"+C.workflow_template,...pin(B.workflow)},prior_runtime_preflight_and_restoration:"SUCCESS_IN_RUN_51936027442",prior_runtime_result:"PARTIAL_ACCEPTANCE_NINE_TWO_ONLY",current_original_import_restoration:"BYTE_IDENTICAL",accepted_module_reexecution:0,parent_directory_metadata_confirmation:{status:"ACTUAL_CURRENT_BASE_EXACT_MATCH",commit:I.baseDirectoryCommit,reference_commit:"71feaef8678b51f9bb246930a57249eba2724e01",entries:I.baseDirectory.length},new_native_actions:0};
 files["successor-baseline/"+C.controller]=B.controller;files["successor-baseline/"+C.workflow_template]=B.workflow;files["successor-baseline/COMBINED_CONTROL_REVIEW.json"]=I.baselinePeer.content;
 files["BASELINE_BINDINGS.json"]=json(baseline);
 files["CONTROL_DELTA.json"]=json({schema:"p196-affine-six-twelve-control-delta-v1",baseline_controller:baseline.controller,current_controller:{path:C.prefix+"/"+C.controller,...pin(S.controller)},baseline_workflow:baseline.workflow,current_workflow:{path:C.prefix+"/"+C.workflow_template,...pin(S.workflow)},controller_substitutions:S.controllerPatches,workflow_substitutions:S.workflowPatches,controller_substitution_count:S.controllerPatches.length,workflow_substitution_count:S.workflowPatches.length,complete_controller_forward_and_inverse:true,complete_workflow_forward_and_inverse:true,changed_callable_regions:S.changedCallables,source_or_audit_edited:false,native_resource_or_parser_change:false,original_restoration_change:false});
 files["FUNCTION_BINDINGS.json"]=json({schema:"p196-affine-six-twelve-function-bindings-v1",baseline_commit:C.baseline_core,regions:S.functionBindings,total_regions:35,non_nested_callables:32,unchanged_non_nested_callables:28,exact_nested_closures:2,changed_non_nested_callables:S.changedCallables,change_scope:"Only endpoint-count literals in the four named callable bodies; other changes are module/endpoint/review/input-pin/branch constants and descriptive text."});
 files["SOURCE_API_BINDINGS.json"]=json({schema:"p196-affine-six-twelve-source-api-bindings-v1",targets:S.targets.map((t,i)=>({module:t.module,source:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},genuine_source_review:t.original_source_review,endpoints:t.endpoints,imports:t.imports,source_and_audit_unedited:true,public_and_expanded_trimmed_types_equal:true,raw_types_equal:eq(S.types.modules[i].raw_public_types,S.types.modules[i].raw_expanded_types),native_status:"PENDING_CURRENT_ORIGINAL_ATTEMPT"})),old_module_count:5,new_module_count:6,new_endpoint_count:12,source_math_reproved:false});
 const failure=JSON.parse(I.targets[5].peer.content).historical_native_failure;
 files["NATIVE_ATTEMPT_LINEAGE.json"]=json({schema:"p196-affine-six-twelve-native-attempt-lineage-v1",prior:{evidence_commit:C.retired_evidence,run_id:51936027442,job_id:160575642811,run_attempt:1,original_terminal_acquisitions:1,original_terminal_status:"CLOSED",log_bytes:55015,log_sha256:"a7049a8edcc0a53547f4b8224dc7be78c115cbe06bfb6862227c6d25ce70a858",accepted_module:"P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile",accepted_endpoints:1,accepted_stages:3,failed_module:"P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile",unattempted_modules:4,partition_attribution:"Root's preserved original result; this preparation does not request or reparse the original terminal.",four_eleven_failure_binding:failure},successor:{accepted_nine_two_excluded:true,target_order:S.targets.map(t=>t.module),new_modules:6,full_endpoints:12,native_stages:18,old_import_only_modules:5,new_thirteen_seven_first_attempt:true,four_prior_unattempted_modules_first_attempt:true,repaired_four_eleven_last:true,original_endpoint_requests:0,accepted_native_reexecutions:0}});
 const oldNames=["original_provider.py","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json","restore_original_members.py","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json"];
 const frames=[["scope.json",B.scope],["PROJECT_CLOSURE.json",B.project],["FULL_TYPE_INVENTORY.json",B.types],["CONTROL_REVIEW_CONTRACT.json",B.contract]].map(([path,before])=>({path,before,after:files[path],before_pin:pin(before),after_pin:pin(files[path]),inverse_rule:"Replace the complete after text with the complete before text."}));
 files["METADATA_DELTA.json"]=json({schema:"p196-affine-six-twelve-metadata-delta-v1",frames,unchanged_old_files:oldNames.map(n=>({path:n,...pin(B.otherFiles[n])})),original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",raw_source_audit_layout_note:"The source and audit are copied byte-exact from their actual pairs. Complete public types are compared using the unchanged parser's trim semantics. ThirteenSeven, Source35 and TenTwelve have differing raw layouts; no parser change or false raw-equality claim."});
 files["READINESS.json"]=json({schema:"p196-affine-six-twelve-readiness-v1",status:"SOURCE_AND_INACTIVE_CONTROLS_PREPARED_REVIEWS_PENDING",source_snapshot:null,source_api_reviews_complete:true,root_control_review:null,independent_control_review:null,original_custody_ready:true,original_restoration_unchanged:true,counts:C.counts,activation_branch:C.activation_branch,activation_performed:false,new_native_actions:0,accepted_module_reexecution:0,original_endpoint_requests:0});
 files["CHECKPOINT.md"]="# Six-module / twelve-endpoint inactive successor\n\nSource/API peers are genuine and copied byte-exact. The fixed order is ThirteenEighteen (2), ThirteenSeven (2), Source35 repair (2), NineFourteenTenTwo (1), TenTwelve (4), and FourEleven repair (1). Accepted NineTwo is excluded. No other pending caller or selector is selected.\n\nThe original five-module import context, original object custody, official runtime, strict stage engine, resource caps, axiom parser, and collector are unchanged from the tested 98e3 packet. This preparation performs no native proof work and claims no new theorem acceptance.\n\nThe complete twelve controller/four workflow inverse is in CONTROL_DELTA.json. All 35 code regions are bound in FUNCTION_BINDINGS.json. Four callable bodies contain only the documented endpoint-count updates. The new branch is "+C.activation_branch+". No ref is created here. Scope is UNFROZEN; both current control reviews and activation base remain null.\n\nThe original run 51936027442 accepted NineTwo, then rejected the old FourEleven scalar endings. Its preserved result is "+C.retired_evidence+". FourEleven is repaired at eed931 and selected last. The other previously unattempted modules are unchanged. ThirteenSeven is new.\n";
 files["AUTHOR_CHECKS.json"]=json({schema:"p196-affine-six-twelve-author-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,scope:"Source/API identity, full imported type binding, exact reversible control delta, immutable baseline function regions, old dependency metadata only.",native_execution:false,independent_control_approval:false,original_endpoint_requests:0});
 files["PREPARATION_MANIFEST.json"]=json({schema:"p196-affine-six-twelve-preparation-manifest-v1",status:"INACTIVE_PREPARATION_CURRENT_CONTROL_REVIEWS_PENDING",source_snapshot:null,reviewed_commit:null,parent_commit:C.base_commit,parent_tree:C.base_tree,reviewed_engine:C.baseline_core,baseline_control_review:baselinePeer,preparation_branch:null,activation_branch:C.activation_branch,prefix:C.prefix,counts:C.counts,target_descriptor_sha256:S.descriptor,controller_patches:S.controllerPatches.length,workflow_patches:S.workflowPatches.length,complete_callable_regions:32,unchanged_callable_regions:28,exact_nested_closures:2,changed_callable_regions:S.changedCallables,source_api_reviews:S.targets.map(t=>t.original_source_review),roles:S.roles,original_objects_inherited:true,new_original_grafts:0,original_member_tree:"7bfb5ed1c3fcfbe470c3418587865eaa6e2d7fc4",genuine_current_control_reviews:null,active_workflow_written:false,files:Object.fromEntries(Object.entries(files).map(([n,t])=>[n,pin(t)]))});
 return{files,checks,targets:S.targets,types:S.types,scope:S.scope,project:S.project,descriptor:S.descriptor,roles:S.roles,contract:S.contract,controllerPatches:S.controllerPatches,workflowPatches:S.workflowPatches,functionBindings:S.functionBindings,changedCallables:S.changedCallables};
}
function buildSixTwelvePreparation(I,U,G){return finishSixTwelveMetadata(bindSixTwelveEngine(buildSixTwelveEngine(buildSixTwelveSources(I,U,G)),pythonRegions));}
