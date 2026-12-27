function bindPersistentRegisterPlan(I, stage2, task, H, progress) {
  const O=JSON.parse(JSON.stringify(stage2.files)),C=stage2.config,clone=x=>JSON.parse(JSON.stringify(x));
  const derivations=clone(stage2.derivations),records=clone(stage2.construction_checks);
  progress.files=O;progress.derivations=derivations;progress.records=records;
  const get=p=>JSON.parse(I[p].raw),generic=[["DepthThreeAliasSeparation0001",task.short],["depth_three_alias_separation_0001",task.snake],["depth-three-alias-separation-0001",task.kebab],["DEPTH_THREE_ALIAS_SEPARATION_0001","PERSISTENT_PREFIX_REGISTER_0001"],["depth_three_alias","persistent_prefix_register"]];
  const rename=s=>generic.reduce((v,[a,b])=>v.split(a).join(b),s);
  const names=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(names):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[rename(k),names(v)])):x;
  const put=(path,value)=>{const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n";return O[path]={raw,pin:H.pinText(raw),value:typeof value==="string"?undefined:value,new_raw:true};};
  const desc=p=>({path:p,...O[p].pin});
  const oldPlan=get("plan.json"),P=names(oldPlan),counts=stage2.counts;
  Object.assign(P,{package:C.package,branch:C.branch,workflow_path:C.workflow_path,module:C.module,endpoint_count:5,endpoints:C.endpoints,
    source_sha256:task.source.sha256,source_git_blob:task.source.git_blob,source_bytes:7372,compile_preparation_commit:task.source_commit,
    parent_source_prefix:task.source_prefix,parent_source_files:5,parent_source_inventory_sha256:O["history/parent_source_inventory.json"].pin.sha256,
    source_api_review_commit:task.independent_API_commit,source_api_review_sha256:O["compile_source/independent_source_API_review.json"].pin.sha256,
    source_preparation_review_sha256:O["compile_source/independent_source_API_review.json"].pin.sha256,source_API_target_selector:"generic_donor",
    source_Root_API_adoption_sha256:O["reference/current_Root_source_API_review.json"].pin.sha256,
    Root_source_API_commit:task.root_API_commit,Root_source_api_review_sha256:O["reference/current_Root_source_API_review.json"].pin.sha256,
    checkout_payload_count:counts.checkout,checkout_payload_bytes:counts.checkout_bytes,checkout_maximum_payload_bytes:counts.checkout_max,checkout_payload_tree:counts.checkout_tree,
    planned_fresh_endpoint_count:5,target_axiom_print_commands:5,first_timeout_seconds:120,official_timeout_by_stage:C.official_timeouts,
    same_object_kernel_timeout_seconds:120,fresh_imported_axiom_audit_timeout_seconds:60,
    scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:240,official_child_outer_timeout_seconds:300,
    reviewed_immediate_template:{...clone(task.donor),manifest:I["source_manifest.json"].pin,accepted_checks_replayed:0,donor_programs_executed:false},
    prospective_current_source_API_required_status:C.source_API_aggregate_status,prospective_current_Root_source_API_required_status:C.Root_source_API_status});
  delete P.official_timeout_per_step;
  P.compiler_command=P.compiler_command.map((v,i,a)=>i>0&&a[i-1]==="--seconds"?"120":v);
  for(const row of get("activation_dispatch_contract.json").bindings){
    if(["plan_sha256","coordinator_sha256","source_manifest_sha256"].includes(row.field))continue;
    const path=rename(row.path);if(!O[path])throw Error("Absent current plan dependency "+path);
    P[row.field]=O[path].pin.sha256;
  }
  const extra={expected_official_protection_shape_sha256:"expected_official_protection_shape.json",
    dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",
    first_attempt_budget_sha256:"metadata/first_attempt_budget.json",stdout_export_contract_sha256:"stdout_export_contract.json",
    parent_source_inventory_sha256:"history/parent_source_inventory.json",
    accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",
    source_Root_API_adoption_sha256:"reference/current_Root_source_API_review.json",Root_source_api_review_sha256:"reference/current_Root_source_API_review.json",
    source_preparation_review_sha256:"compile_source/independent_source_API_review.json"};
  for(const[field,path]of Object.entries(extra))P[field]=O[path].pin.sha256;
  P.compile_source_files=oldPlan.compile_source_files.map(row=>{const path=rename(row.path);return{path,...O["compile_source/"+path].pin};});
  P.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:"decode"+task.short+"OwnedCompileAndOfficialDiagnostics"};
  P.stdout_diagnostic.sha256=O["print_retained_diagnostics.py"].pin.sha256;
  P.fresh_imported_audit_query="import "+C.module+"\n"+C.endpoints.map(e=>"#print axioms "+e+"\n").join("");
  P.donor_operations=clone(oldPlan.donor_operations);
  put("plan.json",P);
  const path="run_first_compile.py";let raw=I[path].raw;const operations=[];
  function apply(before,after,label,required=true){
    if(before===after)return;
    const offsets=[];for(let at=0;(at=raw.indexOf(before,at))!==-1;at+=before.length)offsets.push(at);
    if(!offsets.length){if(required)throw Error("Missing coordinator current literal "+label+" :: "+before);return;}
    const before_identity=H.pinText(raw);
    raw=raw.split(before).join(after);
    operations.push({before,after,label,occurrences:offsets.length,offsets_before:offsets,before_identity,after_identity:H.pinText(raw)});
  }
  for(const[a,b]of generic)apply(a,b,"Current module/path/status spelling",false);
  const changes=[
    [I["plan.json"].pin.sha256,O["plan.json"].pin.sha256,"Current immutable plan digest"],
    [oldPlan.source_sha256,task.source.sha256,"Unchanged generic mathematical source"],
    [oldPlan.source_api_review_sha256,O["compile_source/independent_source_API_review.json"].pin.sha256,"Exact aggregate independent source/API review"],
    ["fresh three-endpoint audit","fresh five-endpoint audit","Current source-stage description"],
    ["review['endpoint_count'] == 3","review['endpoint_count'] == 5","Five-endpoint independent operations scope"],
    ["plan['source_sha256'], 2317","plan['source_sha256'], 7372","Exact source snapshot and installed target length"],
    ["audit of the three exact endpoints","audit of the five exact endpoints","Five-endpoint next-stage description"],
    ["'target_axiom_print_commands': 3","'target_axiom_print_commands': 5","Preserved source print count"],
    ["plan['endpoint_count'] == 3","plan['endpoint_count'] == 5","Fixed current plan endpoint count"],
    [JSON.stringify(oldPlan.endpoints.map(rename)),JSON.stringify(C.endpoints),"Exact ordered generic-register endpoints"],
    ["plan['source_bytes'] == 2317","plan['source_bytes'] == 7372","Fixed current plan source length"],
    ["official['source_bytes'] == 2317","official['source_bytes'] == 7372","Same source official evidence"],
    ["official['fresh_endpoint_audits'] == 3","official['fresh_endpoint_audits'] == 5","Fresh endpoint receipt count"],
    ["'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 5","Final current invocation count"],
    ["cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 120","Current strict compiler receipt bound"],
    ["plan['first_timeout_seconds'] == 60 and plan['official_timeout_per_step'] == 60","plan['first_timeout_seconds'] == 120 and\n         plan['official_timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}","Distinct fixed compile/kernel/audit limits"],
    ["'--group', GROUP, '--seconds', '60'","'--group', GROUP, '--seconds', '120'","Exact reviewed first compiler command"],
    ["child(plan['compiler_command'], STATE / 'compile_helper.log', 180","child(plan['compiler_command'], STATE / 'compile_helper.log', 240","Bounded compile-helper outer supervision"],
    ["child(command, STATE / 'official_wrapper.log', 180","child(command, STATE / 'official_wrapper.log', 300","Bounded two-stage official outer supervision"]
  ];
  for(const[a,b,label]of changes)apply(a,b,label);
  let inverse=raw;
  for(const op of [...operations].reverse())for(const at of op.offsets_before.map((v,n)=>v+n*(op.after.length-op.before.length)).reverse()){
    if(inverse.slice(at,at+op.after.length)!==op.after)throw Error("Coordinator positional inverse");
    inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);
  }
  if(inverse!==I[path].raw)throw Error("Coordinator exact inverse failed");
  O[path]={raw,pin:H.pinText(raw),new_raw:true};
  derivations[path]={donor_commit:task.donor.commit,donor_path:task.donor.prefix+"/"+path,donor:I[path].pin,current:O[path].pin,
    operations,operation_count:operations.length,substitution_count:operations.reduce((s,x)=>s+x.occurrences,0),forward_inverse_exact:true,source_program_evaluated:false};
  records.push({id:"forward_inverse/"+path,status:"PASS",operations:operations.length,substitutions:derivations[path].substitution_count});
  const api={commit:task.independent_API_commit,record:O["compile_source/independent_source_API_review.json"].pin,
    selector:"generic_donor",readback_commit:task.independent_API_readback,retained_source_comparisons:632,retained_static_observations:18,replayed:0};
  const rootAPI={commit:task.root_API_commit,path:task.root_API_path,record:O["reference/current_Root_source_API_review.json"].pin,
    distinct_resolved_bindings:36,initial_selector_failure_preserved:true,replayed:0};
  const scope=names(get("scope_and_acceptance_contract.json"));
  Object.assign(scope,{source:clone(task.source),source_commit:task.source_commit,source_API:api,Root_source_API:rootAPI,
    endpoints:C.endpoints,endpoint_count:5,planned_fresh_endpoint_count:5,compiler_timeout_seconds:120,
    official_timeout_by_stage:C.official_timeouts,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_audit_timeout_seconds:60,
    scheduled_proof_stage_budget_seconds:300,
    mathematical_scope:"For an abstract stable PrefixRegister, the remembered prefix follows the width-bounded view. The concrete two-pair wrapper preserves acceptance for the supplied DFA and optional center, exposes the first two labels modulo 19, separates two stated alias pairs, and lifts Closed, Safe and original-seed acceptance only when those same-DFA premises are supplied. It proves no invariant existence or numeric-candidate correspondence. The later focused wrapper remains outside this stage."});
  delete scope.official_timeout_per_step;
  put("scope_and_acceptance_contract.json",scope);
  const boundary=names(get("source_only_boundary.json"));
  Object.assign(boundary,{source:{module:C.module,namespace:C.namespace,short_name:C.short,source_commit:task.source_commit,source_prefix:task.source_prefix,source:clone(task.source),endpoints:C.endpoints},
    source_API:api,Root_source_API:rootAPI,reviewed_template:clone(task.donor),
    checkout_bytes:counts.checkout_bytes,checkout_payloads:counts.checkout,checkout_maximum_payload_bytes:counts.checkout_max,
    ordered_endpoint_count:5,first_compile_timeout_seconds:120,official_timeout_by_stage:C.official_timeouts,
    same_object_kernel_timeout_seconds:120,fresh_imported_axiom_audit_timeout_seconds:60,scheduled_proof_stage_budget_seconds:300});
  delete boundary.official_timeout_per_step;
  put("source_only_boundary.json",boundary);
  const dispatch=names(get("activation_dispatch_contract.json"));
  dispatch.bindings=dispatch.bindings.map(row=>({...row,identity:row.path==="source_manifest.json"?null:clone(O[row.path].pin),
    binding:row.path==="source_manifest.json"?"RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED":"EXACT_CURRENT_SOURCE_BYTES"}));
  dispatch.required_review_fields_count=null;dispatch.required_decoder_review_fields_count=null;
  put("activation_dispatch_contract.json",dispatch);
  put("metadata/named_dispatch_fields.json",{schema:"p196.persistent_register.current_named_dispatch_fields.v1",
    source:O["run_first_compile.py"].pin,field_count:dispatch.bindings.length,bindings:clone(dispatch.bindings),
    actual_dispatch:null,actual_source_commit:null,execution_authorized:false});
  put("metadata/program_source_derivations.json",{schema:"p196.persistent_register.exact_program_derivations.v1",donor:task.donor,current_target_source:task.source,
    programs:derivations,changed_programs:Object.keys(derivations).length,unchanged_programs:0,
    operations:Object.values(derivations).reduce((n,d)=>n+d.operation_count,0),
    substitutions:Object.values(derivations).reduce((n,d)=>n+d.substitution_count,0),
    programs_evaluated:0,mathematical_source_modified:false,
    changed_control_scope:["Exact new source/API nested-selector and genuine Root schema binding","Per-stage fixed 120-second kernel and 60-second audit limits and separate receipts","New module/path/protocol, five endpoints, exact fixture digests","Original source-directory sparse checkout and upload paths"]});
  return {...stage2,files:O,config:C,derivations,construction_checks:records,plan:P,source_API:api,Root_source_API:rootAPI,coordinator_pending:false};
}