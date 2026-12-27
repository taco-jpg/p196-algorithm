function constructDepthThreePlanAndCoordinator(D, stage2, stage1, root, task, H) {
 const O=JSON.parse(JSON.stringify(stage2.files)),C=stage2.config,derivations=JSON.parse(JSON.stringify(stage2.derivations));
 const old=k=>D["donor_inputs/"+k],get=k=>JSON.parse(old(k).raw),clone=x=>JSON.parse(JSON.stringify(x));
 const generic=[["GuardedHornSeparation0001",C.short],["guarded_horn_separation_0001",C.snake],["guarded-horn-separation-0001",C.kebab],["GUARDED_HORN_SEPARATION_0001","DEPTH_THREE_ALIAS_SEPARATION_0001"],["persistent_quotient_separation_0001",C.snake],["guarded_horn","depth_three_alias"]];
 const rename=s=>generic.reduce((x,[a,b])=>x.split(a).join(b),s);
 const names=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(names):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[rename(k),names(v)])):x;
 const put=(path,value)=>{const raw=JSON.stringify(value,null,2)+"\n";O[path]={raw,pin:H.pinText(raw),value,new_raw:true};return O[path];};
 const desc=path=>({path,...O[path].pin});
 const projection=clone(O["owned_decoder/role_projection.json"].value);
 projection.producer={path:"print_retained_diagnostics.py",mode:"100644",...O["print_retained_diagnostics.py"].pin};
 projection.decoder={path:"owned_decoder/decode_owned_original.js",mode:"100644",...O["owned_decoder/decode_owned_original.js"].pin};
 put("owned_decoder/role_projection.json",projection);
 const dec=clone(O["owned_decoder/binding_contract.json"].value);
 dec.current_role_projection=desc("owned_decoder/role_projection.json");
 dec.current_dependency_guard_sha256=O["require_actual_dependencies.py"].pin.sha256;
 put("owned_decoder/binding_contract.json",dec);
 const intake=clone(O["original_intake_contract.json"].value);
 intake.fixed_role_projection=desc("owned_decoder/role_projection.json");
 intake.source_commit=task.source_commit;
 put("original_intake_contract.json",intake);
 const donor={commit:"e57eefc67ee9856d2d2303b794b38c1e694720fd",prefix:"reproduction/actual196_candidate110_split21_41ada/persistent_quotient_separation_0001/hosted_first_compile",manifest:old("source_manifest.json").pin,Root_source_adoption:"55d4c460930a29ab418bf8934ebc08b042e1ecfa",actual_independent_FULL_commit:"195f5fde454add49dd4c0150985fbbf4d2795517",actual_independent_FULL_review:old("reference/accepted_Guarded_actual_FULL_review.json").pin,accepted_checks_replayed:0,donor_programs_executed:false};
 const plan=names(get("plan.json"));
 const eps=C.endpoints,counts=stage1.counts;
 Object.assign(plan,{module:C.module,endpoint_count:3,endpoints:eps,source_sha256:task.source.sha256,source_git_blob:task.source.git_blob,source_bytes:task.source.bytes,compile_preparation_commit:task.source_commit,parent_source_prefix:task.source_prefix,parent_source_files:5,parent_source_inventory_sha256:O["history/parent_source_inventory.json"].pin.sha256,source_api_review_commit:task.independent_API_commit,source_api_review_sha256:O["compile_source/independent_source_API_review.json"].pin.sha256,source_preparation_review_sha256:O["compile_source/independent_source_API_review.json"].pin.sha256,source_Root_API_adoption_sha256:root.pin.sha256,Root_source_API_commit:task.root_API_commit,Root_source_api_review_sha256:root.pin.sha256,checkout_payload_count:counts.checkout,checkout_payload_bytes:counts.checkout_bytes,checkout_maximum_payload_bytes:counts.checkout_max,checkout_payload_tree:counts.checkout_tree,planned_fresh_endpoint_count:3,target_axiom_print_commands:3,reviewed_immediate_template:donor});
 for(const row of get("activation_dispatch_contract.json").bindings){
  if(["plan_sha256","coordinator_sha256","source_manifest_sha256"].includes(row.field))continue;
  const path=rename(row.path);if(!O[path])throw Error("Current plan binding missing "+path);
  plan[row.field]=O[path].pin.sha256;
 }
 const extra={expected_official_protection_shape_sha256:"expected_official_protection_shape.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json",stdout_export_contract_sha256:"stdout_export_contract.json",parent_source_inventory_sha256:"history/parent_source_inventory.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",source_Root_API_adoption_sha256:"reference/current_Root_source_API_review.json",Root_source_api_review_sha256:"reference/current_Root_source_API_review.json",source_preparation_review_sha256:"compile_source/independent_source_API_review.json"};
 for(const [field,path]of Object.entries(extra))plan[field]=O[path].pin.sha256;
 plan.compile_source_files=get("plan.json").compile_source_files.map(row=>{const path=rename(row.path);return{path,...O["compile_source/"+path].pin};});
 plan.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:"decodeDepthThreeAliasSeparation0001OwnedCompileAndOfficialDiagnostics"};
 plan.stdout_diagnostic.sha256=O["print_retained_diagnostics.py"].pin.sha256;
 plan.fresh_imported_audit_query="import "+C.module+"\n"+eps.map(e=>"#print axioms "+e+"\n").join("");
 plan.donor_operations=clone(get("plan.json").donor_operations);
 plan.prospective_current_source_API_required_status="PASS_DEPTH_THREE_ALIAS_SEPARATION_0001_PHYSICAL_SOURCE_API";
 put("plan.json",plan);
 const path="run_first_compile.py",donorSource=old(path);let raw=donorSource.raw;const ops=[];
 function apply(before,after,label,required=true){
  if(before===after)return;const count=raw.split(before).length-1;if(!count){if(required)throw Error("Missing coordinator literal "+label);return;}
  const offsets=[];for(let at=0;(at=raw.indexOf(before,at))!==-1;at+=before.length)offsets.push(at);
  const beforePin=H.pinText(raw);raw=raw.split(before).join(after);ops.push({before,after,label,occurrences:count,offsets_before:offsets,before_identity:beforePin,after_identity:H.pinText(raw)});
 }
 for(const [a,b]of generic)apply(a,b,"Current target/path/status spelling",false);
 const oldPlan=get("plan.json"),renamedOldEndpoints=oldPlan.endpoints.map(rename);
 const changes=[
  [old("plan.json").pin.sha256,O["plan.json"].pin.sha256,"Current frozen plan pin"],
  [oldPlan.source_sha256,task.source.sha256,"Exact unchanged new mathematical source"],
  [oldPlan.source_api_review_sha256,O["compile_source/independent_source_API_review.json"].pin.sha256,"Current genuine independent source/API"],
  ["fresh two-endpoint audit","fresh three-endpoint audit","Current endpoint wording"],
  ["review['endpoint_count'] == 2","review['endpoint_count'] == 3","Consumed operations endpoint count"],
  ["len(parent_inventory['files']) == 4","len(parent_inventory['files']) == 5","Exact current canonical source custody rows"],
  ["Four exact published current mathematical-source custody inputs","Five exact published current mathematical-source custody inputs","Current source custody description"],
  ["plan['source_sha256'], 2749","plan['source_sha256'], 2317","Exact source snapshot/target size guards"],
  ["audit of the two exact endpoints","audit of the three exact endpoints","Current next-stage description"],
  ["'target_axiom_print_commands': 2","'target_axiom_print_commands': 3","Existing target print count"],
  ["plan['endpoint_count'] == 2","plan['endpoint_count'] == 3","Current plan endpoint count"],
  [JSON.stringify(renamedOldEndpoints),JSON.stringify(eps),"Exact ordered endpoint names"],
  ["plan['source_bytes'] == 2749","plan['source_bytes'] == 2317","Exact plan source size"],
  ["official['source_bytes'] == 2749","official['source_bytes'] == 2317","Same source official receipt size"],
  ["official['fresh_endpoint_audits'] == 2","official['fresh_endpoint_audits'] == 3","Exact official receipt audit count"],
  ["'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 3","Completion audit count"]
 ];
 for(const [a,b,label]of changes)apply(a,b,label);
 let inverse=raw;for(const op of [...ops].reverse()){for(const at of op.offsets_before.map((v,n)=>v+n*(op.after.length-op.before.length)).reverse()){if(inverse.slice(at,at+op.after.length)!==op.after)throw Error("Coordinator inverse span");inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);}}
 if(inverse!==donorSource.raw)throw Error("Coordinator inverse mismatch");
 O[path]={raw,pin:H.pinText(raw),new_raw:true};
 derivations[path]={donor_commit:donor.commit,donor:donorSource.pin,current:O[path].pin,operations:ops,operation_count:ops.length,substitution_count:ops.reduce((n,x)=>n+x.occurrences,0),forward_inverse_exact:true,source_program_evaluated:false};
 derivations["official/replay_owned_module.py"]={donor_commit:donor.commit,donor:old("official/replay_owned_module.py").pin,current:O["official/replay_owned_module.py"].pin,operations:[],operation_count:0,substitution_count:0,unchanged:true,forward_inverse_exact:true,source_program_evaluated:false};
 const api={commit:task.independent_API_commit,record:O["compile_source/independent_source_API_review.json"].pin,readback_commit:task.independent_API_readback,accepted_checks:53,semantic_obligations:11,replayed:0};
 const rootAPI={commit:task.root_API_commit,record:root.pin,accepted_checks:13,replayed:0};
 const scope=names(get("scope_and_acceptance_contract.json"));
 Object.assign(scope,{source:clone(task.source),source_commit:task.source_commit,source_API:api,Root_source_API:rootAPI,endpoints:eps,endpoint_count:3,planned_fresh_endpoint_count:3,mathematical_scope:"For arbitrary N and one supplied DFA M, the unchanged source supplies a finite checkBadChain theorem, derives rejection of ([2,17,11], some 14) from the same Closed M and Safe M, and separates its prefix state from ([10,6,14], some 14) only when that positive acceptance is supplied. No original196 reachability, closed/safe automaton existence, unconditional positive acceptance or P196 resolution is claimed."});
 put("scope_and_acceptance_contract.json",scope);
 const boundary=names(get("source_only_boundary.json"));
 Object.assign(boundary,{source:{module:C.module,namespace:C.namespace,short_name:C.short,source_commit:task.source_commit,source_prefix:task.source_prefix,source:clone(task.source),endpoints:eps},source_API:api,Root_source_API:rootAPI,reviewed_template:donor,checkout_bytes:counts.checkout_bytes,checkout_payloads:counts.checkout,checkout_maximum_payload_bytes:counts.checkout_max,ordered_endpoint_count:3});
 put("source_only_boundary.json",boundary);
 const dispatch=names(get("activation_dispatch_contract.json"));
 dispatch.bindings=dispatch.bindings.map(row=>({...row,identity:row.path==="source_manifest.json"?null:clone(O[row.path].pin),binding:row.path==="source_manifest.json"?"RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED":"EXACT_CURRENT_SOURCE_BYTES"}));
 dispatch.required_review_fields_count=99;dispatch.required_decoder_review_fields_count=49;
 put("activation_dispatch_contract.json",dispatch);
 put("metadata/named_dispatch_fields.json",{schema:"p196.depth_three_alias.current_named_dispatch_fields.v1",field_count:dispatch.bindings.length,bindings:clone(dispatch.bindings),actual_dispatch:null,actual_source_commit:null,execution_authorized:false});
 put("metadata/program_source_derivations.json",{schema:"p196.depth_three_alias.exact_program_derivations.v1",donor,current_target_source:task.source,programs:derivations,changed_programs:Object.values(derivations).filter(d=>!d.unchanged).length,unchanged_programs:Object.values(derivations).filter(d=>d.unchanged).length,operations:Object.values(derivations).reduce((n,d)=>n+d.operation_count,0),substitutions:Object.values(derivations).reduce((n,d)=>n+d.substitution_count,0),programs_evaluated:0,mathematical_source_modified:false});
 return {files:O,config:C,derivations,plan,donor,counts,construction_checks:[...stage2.construction_checks,{id:"exact_inverse/run_first_compile.py",status:"PASS",operations:ops.length,substitutions:derivations[path].substitution_count}],coordinator_pending_current_plan:false};
}
