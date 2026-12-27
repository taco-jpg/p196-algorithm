function constructDepthThreeProgramsStage2(D, stage1, root, task, H) {
  const O=JSON.parse(JSON.stringify(stage1.files)), C=stage1.config, derivations={}, construction_checks=[];
  const old=k=>D["donor_inputs/"+k], get=k=>JSON.parse(old(k).raw), clone=x=>JSON.parse(JSON.stringify(x));
  const generic=[["GuardedHornSeparation0001",C.short],["guarded_horn_separation_0001",C.snake],["guarded-horn-separation-0001",C.kebab],["GUARDED_HORN_SEPARATION_0001","DEPTH_THREE_ALIAS_SEPARATION_0001"],["persistent_quotient_separation_0001",C.snake],["guarded_horn","depth_three_alias"]];
  const rename=s=>generic.reduce((a,[b,c])=>a.split(b).join(c),s);
  const names=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(names):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[rename(k),names(v)])):x;
  const put=(path,value)=>{const raw=JSON.stringify(value,null,2)+"\n";O[path]={raw,pin:H.pinText(raw),value,new_raw:true};return O[path];};
  const desc=path=>({path,...O[path].pin});
  function derive(path,changes) {
    const source=old(path);let raw=source.raw;const ops=[];
    const apply=(before,after,required=false,label="literal")=>{
      if(before===after)return;
      const count=raw.split(before).length-1;if(!count){if(required)throw new Error("Missing "+label+" in "+path);return;}
      const beforePin=H.pinText(raw),positions=[];for(let at=0;(at=raw.indexOf(before,at))!==-1;at+=before.length)positions.push(at);
      raw=raw.split(before).join(after);ops.push({before,after,occurrences:count,offsets_before:positions,label,before_identity:beforePin,after_identity:H.pinText(raw)});
    };
    for(const [a,b]of generic)apply(a,b,false,"module/path/protocol spelling");
    for(const change of changes)apply(change[0],change[1],change[2]!==false,change[3]||"current exact binding");
    let inverse=raw;for(const op of [...ops].reverse()){
      const positions=op.offsets_before.map((at,n)=>at+n*(op.after.length-op.before.length));
      for(const at of positions.reverse()){
        if(inverse.slice(at,at+op.after.length)!==op.after)throw new Error('Positional inverse span mismatch '+path);
        inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);
      }
    }
    if(inverse!==source.raw)throw new Error("Nonexact positional inverse "+path);
    O[path]={raw,pin:H.pinText(raw),new_raw:true};
    derivations[path]={donor_commit:"e57eefc67ee9856d2d2303b794b38c1e694720fd",donor:source.pin,current:O[path].pin,operations:ops,operation_count:ops.length,substitution_count:ops.reduce((n,x)=>n+x.occurrences,0),forward_inverse_exact:true,source_program_evaluated:false};
    construction_checks.push({id:"exact_inverse/"+path,status:"PASS",operations:ops.length,substitutions:derivations[path].substitution_count});
    return O[path];
  }
  const oldSource="55c5a96405712ca74ad81bc47d65f24441e373a565efcaf6a0c8d316bb254b21",newSource=task.source.sha256,oldAPI="e3beb8272084b573bca8bd0243d9218452162e007ded3f67961f29fe6435343b";
  derive("compile_source/harness/compile_new_module.py",[[old("compile_source/harness/execution_inputs.json").pin.sha256,O["compile_source/harness/execution_inputs.json"].pin.sha256]]);
  const contract=names(get("compile_source/first_compile_contract.json"));
  Object.assign(contract,{source_boundary_commit:task.source_commit,module:C.module,source_sha256:task.source.sha256,source_bytes:task.source.bytes,source_review_sha256:O["compile_source/independent_source_API_review.json"].pin.sha256,source_review_status:"PASS_DEPTH_THREE_ALIAS_SEPARATION_0001_PHYSICAL_SOURCE_API",harness_sha256:O["compile_source/harness/compile_new_module.py"].pin.sha256,execution_inputs_sha256:O["compile_source/harness/execution_inputs.json"].pin.sha256,inventory_sha256:O["compile_source/harness/import_inventory.json"].pin.sha256,endpoint_plan_sha256:O["compile_source/harness/endpoint_plan.json"].pin.sha256,requirements_sha256:O["requirements.json"].pin.sha256,endpoint_count:3,endpoints:C.endpoints,Root_source_API_commit:task.root_API_commit,Root_source_API_review_sha256:root.pin.sha256,planned_fresh_endpoint_count:3,target_axiom_print_commands:3});
  put("compile_source/first_compile_contract.json",contract);
  derive("install_new_source.py",[[old("compile_source/first_compile_contract.json").pin.sha256,O["compile_source/first_compile_contract.json"].pin.sha256],["38a7c4e6aae01e473200d20b7353a1f0a0436616",task.source_commit],["PASS_DEPTH_THREE_ALIAS_SEPARATION_0001_SOURCE_API","PASS_DEPTH_THREE_ALIAS_SEPARATION_0001_PHYSICAL_SOURCE_API"],[oldSource,newSource]]);
  const index=O["checkout_payload_index.json"].value;
  derive("restore_inputs.py",[[old("requirements.json").pin.sha256,O["requirements.json"].pin.sha256],[old("checkout_payload_index.json").pin.sha256,O["checkout_payload_index.json"].pin.sha256],["CHECKOUT_INDEX_BYTES = 4619","CHECKOUT_INDEX_BYTES = "+O["checkout_payload_index.json"].pin.bytes],["c150e66259b7f990773f2363c1ed918a336e265c",index.git_tree],["index['total_payload_bytes'] == 1232593","index['total_payload_bytes'] == "+index.total_payload_bytes]]);
  const priorRoot="root_review['independent_review_commit'] == plan['source_api_review_commit'] and\n         root_review['independent_review_record']['sha256'] == plan['source_api_review_sha256'] and\n         root_review['actual_object'] is None and root_review['actual_compile'] is None and";
  const currentRoot="root_review['independent_review']['commit'] == plan['source_api_review_commit'] and\n         root_review['independent_review']['record']['sha'] == plan['source_api_review_sha256'] and\n         root_review['independent_review']['record']['blob'] == source_review_identity['git_blob'] and\n         root_review['independent_review']['record']['bytes'] == source_review_identity['bytes'] and\n         root_review['source_status'] == 'UNCOMPILED' and root_review['actual_object'] is None and\n         type(root_review['compiler_calls']) is int and root_review['compiler_calls'] == 0 and";
  const insertion="    root_contract = contracts['Root_source_api']";
  const inserted="    source_review_raw = (package / 'compile_source/independent_source_API_review.json').read_bytes()\n    source_review_identity = {'bytes': len(source_review_raw),\n        'git_blob': hashlib.sha1(b'blob ' + str(len(source_review_raw)).encode('ascii') + b'\\x00' + source_review_raw).hexdigest()}\n    root_contract = contracts['Root_source_api']";
  derive("require_actual_dependencies.py",[["== 2749","== 2317"],["PASS_DEPTH_THREE_ALIAS_SEPARATION_0001_SOURCE_API","PASS_DEPTH_THREE_ALIAS_SEPARATION_0001_PHYSICAL_SOURCE_API"],[insertion,inserted,true,"Bind nested actual Root peer descriptor"],[priorRoot,currentRoot,true,"Current Root adoption nested peer and explicit uncompiled schema"]]);
  O["official/replay_owned_module.py"]={raw:old("official/replay_owned_module.py").raw,pin:old("official/replay_owned_module.py").pin,new_raw:false};
  const shortEndpoints=JSON.stringify(C.endpoints.map(x=>x.split(".").pop())).replaceAll('","','", "');
  derive("official/run_same_object.py",[[oldSource,newSource],["SOURCE_BYTES = 2749","SOURCE_BYTES = 2317"],["audit two endpoints","audit three endpoints"],["endpoint['endpoint_count'] == 2","endpoint['endpoint_count'] == 3"],["review['endpoint_count'] == 2","review['endpoint_count'] == 3"],['["accepted_input_requires_separation", "actual196_quotient_split_required"]',shortEndpoints],["Exactly the accepted two endpoint statements","Exactly the accepted three endpoint statements"],["fresh_endpoint_audits=2","fresh_endpoint_audits=3"],["'fresh_endpoint_audits': 2","'fresh_endpoint_audits': 3"]]);
  derive("print_retained_diagnostics.py",[]);
  derive("owned_decoder/decode_owned_original.js",[]);
  derive("workflow.yml.draft",[]);
  const stdout=names(get("stdout_export_contract.json"));stdout.producer=desc("print_retained_diagnostics.py");stdout.source={module:C.module,...task.source};stdout.endpoint_count=3;stdout.endpoints=C.endpoints;stdout.source_stages.endpoint_count=3;
  put("stdout_export_contract.json",stdout);
  const dec=names(get("owned_decoder/binding_contract.json"));dec.decoder=desc("owned_decoder/decode_owned_original.js");dec.producer=desc("print_retained_diagnostics.py");dec.scope.source=clone(task.source);dec.scope.endpoint_count=3;dec.scope.endpoints=C.endpoints;
  dec.accepted_donor=clone(get("owned_decoder/binding_contract.json").accepted_donor);
  dec.reviewed_immediate_template={commit:"e57eefc67ee9856d2d2303b794b38c1e694720fd",decoder:old("owned_decoder/decode_owned_original.js").pin,Root_source_adoption:"55d4c460930a29ab418bf8934ebc08b042e1ecfa",actual_independent_FULL_commit:"195f5fde454add49dd4c0150985fbbf4d2795517",actual_independent_FULL_review:old("reference/accepted_Guarded_actual_FULL_review.json").pin,old_comparisons_replayed:0};
  put("owned_decoder/binding_contract.json",dec);
  const intake=names(get("original_intake_contract.json"));intake.decoder=desc("owned_decoder/decode_owned_original.js");intake.producer=desc("print_retained_diagnostics.py");intake.source=clone(task.source);intake.endpoint_count=3;intake.endpoints=C.endpoints;intake.sequence=intake.sequence.map(s=>s.replaceAll("two-endpoint","three-endpoint").replaceAll("two endpoint","three endpoint"));
  put("original_intake_contract.json",intake);
  const projection=names(get("owned_decoder/role_projection.json"));put("owned_decoder/role_projection.json",projection);
  return {files:O,config:C,derivations,construction_checks,coordinator_pending_current_plan:true};
}