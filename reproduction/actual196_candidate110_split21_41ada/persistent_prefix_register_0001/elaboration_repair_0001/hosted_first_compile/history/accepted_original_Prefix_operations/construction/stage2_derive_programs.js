function derivePersistentRegisterPrograms(I, stage1, task, H, progress) {
  const O=JSON.parse(JSON.stringify(stage1.files)),C=stage1.config,derivations={},records=[];
  progress.files=O;progress.derivations=derivations;progress.records=records;
  const clone=x=>JSON.parse(JSON.stringify(x)),get=p=>JSON.parse(I[p].raw);
  const generic=[["DepthThreeAliasSeparation0001",task.short],["depth_three_alias_separation_0001",task.snake],
    ["depth-three-alias-separation-0001",task.kebab],["DEPTH_THREE_ALIAS_SEPARATION_0001","PERSISTENT_PREFIX_REGISTER_0001"],["depth_three_alias","persistent_prefix_register"]];
  const rename=s=>generic.reduce((v,[a,b])=>v.split(a).join(b),s);
  const names=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(names):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[rename(k),names(v)])):x;
  const put=(path,value)=>{const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n";return O[path]={raw,pin:H.pinText(raw),value:typeof value==="string"?undefined:value,new_raw:true};};
  const desc=p=>({path:p,...O[p].pin});
  function derive(path,changes,renameGeneric=true) {
    let raw=I[path].raw;const operations=[];
    function apply(before,after,label,required=true) {
      if(before===after)return;
      const positions=[];for(let at=0;(at=raw.indexOf(before,at))!==-1;at+=before.length)positions.push(at);
      if(!positions.length){if(required)throw Error("Missing source literal "+path+" :: "+label+" :: "+before);return;}
      const before_identity=H.pinText(raw);
      raw=raw.split(before).join(after);
      operations.push({before,after,label,occurrences:positions.length,offsets_before:positions,before_identity,after_identity:H.pinText(raw)});
    }
    if(renameGeneric)for(const[a,b]of generic)apply(a,b,"Current module/path/protocol spelling",false);
    for(const[a,b,label,required]of changes)apply(a,b,label,required!==false);
    let inverse=raw;
    for(const op of [...operations].reverse())for(const at of op.offsets_before.map((v,n)=>v+n*(op.after.length-op.before.length)).reverse()){
      if(inverse.slice(at,at+op.after.length)!==op.after)throw Error("Positional inverse span "+path);
      inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);
    }
    if(inverse!==I[path].raw)throw Error("Exact inverse mismatch "+path);
    O[path]={raw,pin:H.pinText(raw),new_raw:true};
    derivations[path]={donor_commit:task.donor.commit,donor_path:task.donor.prefix+"/"+path,donor:I[path].pin,current:O[path].pin,
      operations,operation_count:operations.length,substitution_count:operations.reduce((n,r)=>n+r.occurrences,0),
      forward_inverse_exact:true,source_program_evaluated:false};
    records.push({id:"forward_inverse/"+path,status:"PASS",operations:operations.length,substitutions:derivations[path].substitution_count});
    return O[path];
  }
  const oldPlan=get("plan.json"),oldSource=oldPlan.source_sha256,oldGenericStatus="PASS_PERSISTENT_PREFIX_REGISTER_0001_PHYSICAL_SOURCE_API";
  derive("compile_source/harness/compile_new_module.py",[
    [I["compile_source/harness/execution_inputs.json"].pin.sha256,O["compile_source/harness/execution_inputs.json"].pin.sha256,"Current protected input digest"],
    ['ap.add_argument("--seconds",type=int,default=60)','ap.add_argument("--seconds",type=int,default=120)',"Current first compiler bound default"]]);
  const contract=names(get("compile_source/first_compile_contract.json"));
  Object.assign(contract,{source_boundary_commit:task.source_commit,module:task.module,source_sha256:task.source.sha256,source_bytes:7372,
    source_review_sha256:O["compile_source/independent_source_API_review.json"].pin.sha256,source_review_status:C.source_API_aggregate_status,
    source_review_target_selector:"generic_donor",Root_source_API_required_status:C.Root_source_API_status,
    harness_sha256:O["compile_source/harness/compile_new_module.py"].pin.sha256,
    execution_inputs_sha256:O["compile_source/harness/execution_inputs.json"].pin.sha256,
    inventory_sha256:O["compile_source/harness/import_inventory.json"].pin.sha256,
    endpoint_plan_sha256:O["compile_source/harness/endpoint_plan.json"].pin.sha256,
    requirements_sha256:O["requirements.json"].pin.sha256,endpoint_count:5,endpoints:C.endpoints,
    compiler_timeout_seconds:120,official_timeout_by_stage:C.official_timeouts,
    same_object_kernel_timeout_seconds:120,fresh_imported_axiom_audit_timeout_seconds:60,
    scheduled_proof_stage_budget_seconds:300,Root_source_API_commit:task.root_API_commit,
    Root_source_API_review_sha256:O["reference/current_Root_source_API_review.json"].pin.sha256,
    planned_fresh_endpoint_count:5,target_axiom_print_commands:5});
  delete contract.official_timeout_per_step;
  put("compile_source/first_compile_contract.json",contract);
  derive("install_new_source.py",[
    [I["compile_source/first_compile_contract.json"].pin.sha256,O["compile_source/first_compile_contract.json"].pin.sha256,"Current contract digest"],
    [oldPlan.compile_preparation_commit,task.source_commit,"Exact original generic source commit"],
    [oldGenericStatus,C.source_API_aggregate_status,"Actual aggregate source review status; nested target bound by guard"],
    [oldSource,task.source.sha256,"Unchanged generic Lean source digest"]]);
  const index=O["checkout_payload_index.json"].value;
  derive("restore_inputs.py",[
    [I["requirements.json"].pin.sha256,O["requirements.json"].pin.sha256,"Current requirements digest"],
    [I["checkout_payload_index.json"].pin.sha256,O["checkout_payload_index.json"].pin.sha256,"Current checkout index digest"],
    ["CHECKOUT_INDEX_BYTES = "+I["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+O["checkout_payload_index.json"].pin.bytes,"Exact current checkout index length"],
    [get("checkout_payload_index.json").git_tree,index.git_tree,"Exact current checkout tree"],
    ["index['total_payload_bytes'] == "+get("checkout_payload_index.json").total_payload_bytes,"index['total_payload_bytes'] == "+index.total_payload_bytes,"Actual current checkout byte sum"]]);
  const oldPeerGate="    need(contracts['schema'] == 'p196-persistent-prefix-register-0001-acceptance-contracts-v1' and\n"+
    "         contracts['source_api']['required_status'] == source_review['status'] ==\n"+
    "         'PASS_PERSISTENT_PREFIX_REGISTER_0001_PHYSICAL_SOURCE_API' and\n"+
    "         source_review.get('reviewed_commit', source_review.get('source_commit')) ==\n"+
    "         plan['compile_preparation_commit'], 'Exact independent source/API subject')";
  const newPeerGate="    need(contracts['schema'] == 'p196-persistent-prefix-register-0001-acceptance-contracts-v1' and\n"+
    "         contracts['source_api']['required_status'] == source_review['status'] ==\n"+
    "         'PASS_ADAPTIVE_THIRD_PREFIX_REGISTER_SOURCE_API' and\n"+
    "         contracts['source_api']['target_selector'] == binding['source_api_target_selector'] == 'generic_donor' and\n"+
    "         source_review['generic_donor']['status'] == 'PASS_SOURCE_API_UNCOMPILED' and\n"+
    "         source_review['generic_donor']['new_compile_required'] is True and\n"+
    "         source_review['generic_donor']['module'] == MODULE and\n"+
    "         source_review['generic_donor']['source']['sha256'] == plan['source_sha256'] and\n"+
    "         source_review['generic_donor']['source']['bytes'] == plan['source_bytes'] and\n"+
    "         source_review['generic_donor']['source']['git_blob'] == plan['source_git_blob'],\n"+
    "         'Exact generic donor selector within the immutable independent aggregate review')";
  const oldRootGate="         root_review['independent_review']['commit'] == plan['source_api_review_commit'] and\n"+
    "         root_review['independent_review']['record']['sha'] == plan['source_api_review_sha256'] and\n"+
    "         root_review['independent_review']['record']['blob'] == source_review_identity['git_blob'] and\n"+
    "         root_review['independent_review']['record']['bytes'] == source_review_identity['bytes'] and\n"+
    "         root_review['source_status'] == 'UNCOMPILED' and root_review['actual_object'] is None and";
  const newRootGate="         root_review['status'] == 'PASS_PERSISTENT_PREFIX_REGISTER_SOURCE_API' and\n"+
    "         root_review['module'] == MODULE and root_review['source']['bytes'] == plan['source_bytes'] and\n"+
    "         root_review['source']['git_blob'] == plan['source_git_blob'] and\n"+
    "         root_review['independent_review_commit'] == plan['source_api_review_commit'] and\n"+
    "         root_review['independent_review']['sha256'] == plan['source_api_review_sha256'] and\n"+
    "         root_review['independent_review']['git_blob'] == source_review_identity['git_blob'] and\n"+
    "         root_review['independent_review']['bytes'] == source_review_identity['bytes'] and\n"+
    "         root_review['source_status'] == 'UNCOMPILED' and root_review['actual']['object'] is None and\n"+
    "         all(value is None for value in root_review['actual'].values()) and\n"+
    "         root_review['public_endpoints'] == [name.rsplit('.', 1)[-1] for name in plan['endpoints']] and\n"+
    "         root_review['accepted_dependencies'] == 13 and root_review['target_closure'] == 14 and";
  derive("require_actual_dependencies.py",[
    ["GuardedHorn restoration","generic-register restoration","Current descriptive scope"],
    ["== 2317","== 7372","Exact unchanged current source length"],
    [oldPeerGate,newPeerGate,"Bind exact nested generic donor, never the focused top-level subject"],
    [oldRootGate,newRootGate,"Genuine Root generic adoption schema and explicit null actual tuple"]]);
  derive("official/replay_owned_module.py",[
    ["TARGETS={","TIMEOUTS={'official_kernel_replay':120,'imported_axiom_audit':60}\nTARGETS={","Separate fixed official-stage bounds"],
    ["'p196-new-transport-first-official-replay-v1'","'p196-persistent-prefix-register-0001-separate-bounds-official-replay-v1'","Current separately bounded receipt schema"],
    ["'timeout_per_step':60","'timeout_by_stage':dict(TIMEOUTS)","Record exact per-stage limits"],
    ["timeout=60,preexec_fn=limits","timeout=TIMEOUTS[kind],preexec_fn=limits","Enforce exact per-stage subprocess timeout"],
    ["'seconds':time.monotonic()-start","'timeout_seconds':TIMEOUTS[kind],'seconds':time.monotonic()-start","Bind each original step's actual configured limit"]
  ],false);
  const shortEndpoints=JSON.stringify(task.endpoint_names).replaceAll('","','", "');
  derive("official/run_same_object.py",[
    [oldSource,task.source.sha256,"Exact current generic source"],
    ["SOURCE_BYTES = 2317","SOURCE_BYTES = 7372","Exact source length"],
    [I["official/replay_owned_module.py"].pin.sha256,O["official/replay_owned_module.py"].pin.sha256,"Exact separately bounded official helper"],
    ["audit three endpoints","audit five endpoints","Five-endpoint audit description"],
    ["endpoint['endpoint_count'] == 3","endpoint['endpoint_count'] == 5","Current endpoint plan count"],
    ["review['endpoint_count'] == 3","review['endpoint_count'] == 5","Current independent consumer count"],
    ['["new_negative_chain_checked", "negative_head_rejected", "accepted_positive_requires_separation"]',shortEndpoints,"Exact five public endpoints"],
    ["Exactly the accepted three endpoint statements","Exactly the accepted five endpoint statements","Current endpoint description"],
    ["cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 120","Current compiler receipt bound"],
    ["'timeout_seconds': 60","'timeout_seconds': step['timeout_seconds']","Individual official receipt retains real step-specific bound"],
    ["        log = helper_receipt.parent / (kind + '.log')","        need(step['timeout_seconds'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}[kind],\n             'Exact original step-specific timeout')\n        log = helper_receipt.parent / (kind + '.log')","Verify separate step bound before receipt export"],
    ["plan['official_timeout_per_step'] == 60","plan['official_timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}","Current official scope has distinct kernel and audit bounds"],
    ["rec['timeout_per_step'] == 60","rec['timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}","Same exact helper bound map"],
    ["fresh_endpoint_audits=3","fresh_endpoint_audits=5","Keyword-form invocation audit count"],
    ["'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 5","Report audit count"]
  ]);
  derive("print_retained_diagnostics.py",[]);
  derive("owned_decoder/decode_owned_original.js",[]);
  derive("workflow.yml.draft",[
    ["reproduction/actual196_candidate110_split21_41ada/"+task.snake+"/physical_certificate_source",task.source_prefix,"Exact original five-file source directory in sparse checkout and artifact preservation"]
  ]);
  const stdout=names(get("stdout_export_contract.json"));
  Object.assign(stdout,{producer:desc("print_retained_diagnostics.py"),source:{module:task.module,...task.source},endpoint_count:5,endpoints:C.endpoints});
  stdout.source_stages.endpoint_count=5;
  put("stdout_export_contract.json",stdout);
  const projection=names(get("owned_decoder/role_projection.json"));
  projection.producer=desc("print_retained_diagnostics.py");projection.decoder=desc("owned_decoder/decode_owned_original.js");
  put("owned_decoder/role_projection.json",projection);
  const decoder=names(get("owned_decoder/binding_contract.json"));
  Object.assign(decoder,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),
    function_name:"decode"+task.short+"OwnedCompileAndOfficialDiagnostics",
    reviewed_immediate_template:{...clone(task.donor),decoder:I["owned_decoder/decode_owned_original.js"].pin,producer:I["print_retained_diagnostics.py"].pin,accepted_checks_replayed:0},
    current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:O["require_actual_dependencies.py"].pin.sha256});
  Object.assign(decoder.scope,{module:task.module,source:clone(task.source),endpoint_count:5,endpoints:C.endpoints});
  put("owned_decoder/binding_contract.json",decoder);
  const intake=names(get("original_intake_contract.json"));
  Object.assign(intake,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),
    source:clone(task.source),source_commit:task.source_commit,endpoint_count:5,endpoints:C.endpoints,fixed_role_projection:desc("owned_decoder/role_projection.json")});
  intake.sequence=intake.sequence.map(s=>s.replaceAll("three-endpoint","five-endpoint").replaceAll("three endpoint","five endpoint"));
  put("original_intake_contract.json",intake);
  return {...stage1,files:O,config:C,derivations,construction_checks:records,coordinator_pending:true};
}