function prepareUniformStripParityScreenFirstCompileRuntime(input,H){
  "use strict";
  const cfg=input.config,old=input.donorRaws,manifest=input.donorManifest;
  const oldPlan=JSON.parse(old["plan.json"]),oldSource=oldPlan.source;
  const encode=x=>JSON.stringify(x,null,2)+"\n";
  const clone=x=>JSON.parse(JSON.stringify(x));
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const output={},programs=[],pinChanges=new Map();
  const oldRoot=oldPlan.Root_source_API,oldPeer=oldPlan.independent_source_API;
  const renamePairs=[
    [cfg.donor.prefix,cfg.prefix],
    [oldRoot.path,cfg.rootAuthority.path],[oldPeer.path,cfg.peerAuthority.path],
    [oldRoot.schema,cfg.rootAuthority.schema],[oldPeer.schema,cfg.peerAuthority.schema],
    [oldRoot.status,cfg.rootAuthority.status],[oldPeer.status,cfg.peerAuthority.status],
    [oldRoot.commit,cfg.rootAuthority.commit],[oldRoot.tree,cfg.rootAuthority.tree],
    ...(oldPeer.commit===oldRoot.commit?[]:[[oldPeer.commit,cfg.peerAuthority.commit]]),
    ...(oldPeer.tree===oldRoot.tree?[]:[[oldPeer.tree,cfg.peerAuthority.tree]]),
    [oldPlan.source_boundary.commit,cfg.source_commit],
    ["Original196TwoBit5_3_11_15Refinement0001","Original196UniformStripParityScreen0001"],
    ["original196_two_bit_5_3_11_15_refinement_0001_first_compile","original196_uniform_strip_parity_screen_0001_first_compile"],
    ["original196-two-bit-5-and-3-11-15-refinement-0001-first-compile","original196-uniform-strip-parity-screen-0001-first-compile"],
    ["compile-original196-two-bit-5-and-3-11-15-refinement","compile-original196-uniform-strip-parity-screen"],
    ["original196_two_bit_5_3_11_15_refinement0001","original196_uniform_strip_parity_screen0001"],
    ["ORIGINAL196_TWO_BIT_5_3_11_15_REFINEMENT","ORIGINAL196_UNIFORM_STRIP_PARITY_SCREEN"],
    ["finalizeOriginal196TwoBit5_3_11_15RefinementFirstCompile","finalizeOriginal196UniformStripParityScreenFirstCompile"],
    ["BOUND_CURRENT_TARGET_SOURCE_API_AND_SINK24","BOUND_CURRENT_TARGET_SOURCE_API_AND_ACCEPTED26"],
    ["BOUND_EXACT_CURRENT_CONFLICT_SOURCE_API_AND_SINK24","BOUND_EXACT_CURRENT_SOURCE_API_AND_ACCEPTED26"],
    ["BOUND_EXACT_ACCEPTED_CONFLICT_SINK24_IMPORTS","BOUND_EXACT_ACCEPTED26_IMPORTS"],
    ["EXACT_SINK24_AND_CURRENT_TARGET_SOURCE_API_BOUND","EXACT_ACCEPTED26_AND_CURRENT_TARGET_SOURCE_API_BOUND"],
    [JSON.parse(old["checkout_payload_index.json"]).git_tree,cfg.checkout.git_tree]
  ];
  function rename(s){if(s===oldPlan.branch)return cfg.branch;if(s===oldPlan.workflow)return cfg.workflow;for(const[a,b]of renamePairs)if(a!==b)s=s.split(a).join(b);return s;}
  function remember(before,after){
    const previous=pinChanges.get(before.sha256);
    if(previous&&!equal(previous.after,after))throw Error("Ambiguous donor pin replacement");
    pinChanges.set(before.sha256,{before,after});
  }
  function put(path,raw,beforePath=path){
    const currentPath=rename(path);output[currentPath]=raw;
    if(Object.hasOwn(old,beforePath))remember(H.describe(old[beforePath]),H.describe(raw));
    return H.describe(raw);
  }
  remember(oldSource,cfg.source);
  put("reference/Root_target_source_API.json",input.rootRaw);
  put("reference/independent_target_source_API.json",input.peerRaw);
  output["prepared_source/Original196UniformStripParityScreen0001.lean"]=input.sourceRaw;
  if(!equal(H.describe(input.sourceRaw),cfg.source))throw Error("Exact accepted Lean body");
  output["reference/Root_combined_FULL.json"]=input.combinedRaw;
  output["reference/Root_filter_FULL.json"]=input.filterRaw;
  if(!equal(H.describe(input.combinedRaw),input.combinedPin)||!equal(H.describe(input.filterRaw),input.filterPin))throw Error("Exact accepted additional authority");
  const dependencyRows=cfg.dependencyRows.map(row=>({...clone(row),source:clone(row.source),object:clone(row.object)}));
  const currentRoot="/tmp/p196_original196_uniform_strip_parity_screen_0001_first_compile";
  const rootBase=currentRoot+"/project/lean/";
  const addedProtected=dependencyRows.flatMap(row=>["source","object"].map(kind=>({path:rootBase+row.module.replace(/\./g,"/")+(kind==="source"?".lean":".olean"),bytes:row[kind].bytes,sha256:row[kind].sha256})));
  function dependencyCounts(v){
    for(const name of ["accepted_dependencies","context_modules","required_dependencies","required_imports","accepted_dependency_modules","required_dependency_modules","current_accepted_dependency_modules","accepted_imports_at_preparation","dependency_count"])if(Object.hasOwn(v,name))v[name]=26;
    for(const name of ["target_reachable_closure","target_closure","total_closure","target_closure_modules","complete_closure_count"])if(Object.hasOwn(v,name))v[name]=27;
  }
  function transform(v,key){
    if(Array.isArray(v)){
      if(equal(v,oldPlan.endpoints))return clone(cfg.endpoints);
      if(key==="direct_imports"&&equal(v,oldPlan.direct_imports))return ["P196.FoldedDFAMonitor.Original196Filter2ExactTailBridge0001"];
      if(key==="endpoints"&&v.length===oldPlan.endpoint_count&&v.every((x,i)=>x&&x.qualified_name===oldPlan.endpoints[i])){
        return cfg.endpoints.map((name,i)=>({...clone(v[0]),index:i,qualified_name:name}));
      }
      return v.map(x=>transform(x));
    }
    if(v!==null&&typeof v==="object"){
      if(v.commit===oldRoot.commit&&v.path===oldRoot.path&&v.selectors)return clone(cfg.rootAuthority);
      if(v.commit===oldPeer.commit&&v.path===oldPeer.path&&v.selectors)return clone(cfg.peerAuthority);
      const change=typeof v.sha256==="string"?pinChanges.get(v.sha256):null;
      const out={};for(const[k,x]of Object.entries(v))out[rename(k)]=transform(x,k);
      if(change){for(const k of ["bytes","sha256","git_blob"])if(Object.hasOwn(v,k))out[k]=change.after[k];}
      return out;
    }
    if(typeof v==="string"){
      if(pinChanges.has(v))return pinChanges.get(v).after.sha256;
      for(const c of pinChanges.values())if(v===c.before.git_blob)return c.after.git_blob;
      return rename(v);
    }
    if(key==="source_bytes"&&v===oldSource.bytes)return cfg.source.bytes;
    if(key==="endpoint_count"&&v===oldPlan.endpoint_count)return cfg.endpoints.length;
    return v;
  }
  function control(path,mutate){
    const before=JSON.parse(old[path]),value=transform(before);
    if(mutate)mutate(value);
    put(path,encode(value));
    return value;
  }
  function program(path){
    const before=old[path];if(typeof before!=="string")throw Error("Missing donor program "+path);
    let text=before;const operations=[];
    function edit(from,to,exact){
      if(from===to)return;
      const positions=[];let cursor=0;
      while(true){const at=text.indexOf(from,cursor);if(at<0)break;positions.push(at);cursor=at+from.length;}
      if(exact!==undefined&&positions.length!==exact)throw Error("Exact edit count "+path+" / "+from);
      if(!positions.length)return;
      const previous=text,previousPin=H.describe(previous);
      text=text.split(from).join(to);
      operations.push({kind:"replace_all_literal",from,to,occurrences:positions.length,before_utf16_positions:positions,before:previousPin,after:H.describe(text)});
    }
    if(path==="AxiomAudit.lean.template"){
      edit(before,"import "+cfg.module+"\n\n"+cfg.endpoints.map(name=>"#print axioms "+name+"\n").join(""),1);
    }else{
      for(const[a,b]of renamePairs)edit(a,b);
      edit(oldPlan.branch.split(oldPlan.scope).join(cfg.scope),cfg.branch);
      edit(oldPlan.workflow.split(oldPlan.scope).join(cfg.scope),cfg.workflow);
      if(path==="require_dependency_FULL.py"){
        edit("ENDPOINTS = "+JSON.stringify(oldPlan.endpoints.map(rename)),
             "ENDPOINTS = "+JSON.stringify(clone(cfg.endpoints)),1);
      }
      if(path==="official/run_same_object.py"){
        edit('plan["endpoint_count"] == '+oldPlan.endpoint_count,'plan["endpoint_count"] == '+cfg.endpoints.length,1);
        edit('len(names) == '+oldPlan.endpoint_count,'len(names) == '+cfg.endpoints.length,1);
      }
      if(path==="metadata/finalize_candidate.js"){
        edit('  const OPERATIONS_PARENT_COMMIT = "'+manifest.parent+'";',
             '  const OPERATIONS_PARENT_COMMIT = "'+cfg.publication_parent.commit+'";',1);
        edit('plan.endpoint_count==='+oldPlan.endpoint_count,'plan.endpoint_count==='+cfg.endpoints.length,1);
        edit('required_shared_values.endpoint_count==='+oldPlan.endpoint_count,'required_shared_values.endpoint_count==='+cfg.endpoints.length,1);
        edit(JSON.stringify(oldPlan.endpoints.map(rename)),JSON.stringify(cfg.endpoints),1);
        // The donor and current contracts each retain exactly one endpoint.
      }
      for(const row of (cfg.extraProgramEdits[path]||[]))edit(row.from,row.to,row.occurrences);
      for(const c of pinChanges.values()){
        edit(c.before.sha256,c.after.sha256);
        if(c.before.git_blob&&c.after.git_blob)edit(c.before.git_blob,c.after.git_blob);
      }
      edit('"bytes": '+oldSource.bytes+',','"bytes": '+cfg.source.bytes+',');
      edit('"bytes":'+oldSource.bytes+',','"bytes":'+cfg.source.bytes+',');
      edit('"source_bytes": '+oldSource.bytes+',','"source_bytes": '+cfg.source.bytes+',');
      if(path==="restore_inputs.py"){
        edit("CHECKOUT_INDEX_BYTES = "+H.describe(old["checkout_payload_index.json"]).bytes,
             "CHECKOUT_INDEX_BYTES = "+H.describe(output["checkout_payload_index.json"]).bytes,1);
      }

    }
    let inverse=text;
    for(const op of operations.slice().reverse()){
      const afterPositions=op.before_utf16_positions.map((p,i)=>p+i*(op.to.length-op.from.length));
      for(let i=afterPositions.length-1;i>=0;i--){
        const p=afterPositions[i];if(inverse.slice(p,p+op.to.length)!==op.to)throw Error("Positional inverse span");
        inverse=inverse.slice(0,p)+op.from+inverse.slice(p+op.to.length);
      }
      if(!equal(H.describe(inverse),op.before))throw Error("Positional inverse pin");
    }
    if(inverse!==before)throw Error("Whole program inverse");
    const current=put(path,text);
    programs.push({path:rename(path),before_path:path,donor_commit:cfg.donor.commit,before:H.describe(before),current,changed:before!==text,operations,exact_forward:true,exact_inverse:true});
  }
  for(const p of ["helpers/restore_runtime_portable.py","helpers/download_bootstrap_artifacts.py","transport/observe_saved_original.js","AxiomAudit.lean.template","official/replay_owned_module.py","transport/decode_owned_directory.js","transport/emit_owned_directory.py","metadata/finalize_candidate.js"])program(p);
  for(const p of ["reference/accepted_Sink_source_manifest.json","reference/prepared_route_source_manifest.json","reference/Root_Sink_FULL.json","reference/Root_Sink_operations.json"])control(p);
  control("minimal_import_map.json",v=>{
    for(const row of dependencyRows){
      const relative="lean/"+row.module.replace(/\./g,"/");
      v.entries.push({module:row.module,imports:row.imports,
        source:{path:relative+".lean",...row.source},
        object:{path:relative+".olean",...row.object,restoration_locator:{kind:"git_blob",repository:"taco-jpg/p196-algorithm",commit:row.authority_commit,...row.object}},
        accepted_status:"GENUINE_ROOT_FULL_ACCEPTED"});
    }
    v.additional_authorities={combined:clone(cfg.combinedAuthority),filter:clone(cfg.filterAuthority)};
  });
  control("requirements.json",v=>{
    dependencyCounts(v);
    v.destinations.push(...addedProtected.map(row=>({...row,content_key:row.sha256})));
    for(const row of dependencyRows)for(const kind of ["source","object"]){const pin=row[kind];v.contents[pin.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:pin.git_blob,authority_commit:row.authority_commit,bytes:pin.bytes,sha256:pin.sha256};}
    v.required_paths=v.destinations.length;v.distinct_payloads=Object.keys(v.contents).length;
    v.required_bytes=v.destinations.reduce((n,row)=>n+row.bytes,0);v.unique_bytes=Object.values(v.contents).reduce((n,row)=>n+row.bytes,0);
    v.accepted_additional_FULL={combined:clone(cfg.combinedAuthority),filter:clone(cfg.filterAuthority)};
  });
  control("checkout_payload_index.json",v=>{
    v.git_tree=cfg.checkout.git_tree;v.entries=clone(cfg.checkout.entries);v.entry_count=cfg.checkout.entry_count;
    v.total_payload_bytes=cfg.checkout.total_payload_bytes;v.maximum_payload_bytes=cfg.checkout.maximum_payload_bytes;
  });
  control("compile_inputs/imports.json",v=>{dependencyCounts(v);v.protected_files.push(...clone(addedProtected));});
  control("compile_inputs/execution_inputs.json",v=>{dependencyCounts(v);v.protected_files.push(...clone(addedProtected));});
  control("target_binding.json",v=>{v.source=clone(cfg.source);v.source_commit=cfg.source_commit;v.source_byte_cap=cfg.source.bytes;v.Root_source_API=clone(cfg.rootAuthority);v.ordered_endpoints=clone(cfg.endpoints);dependencyCounts(v);v.direct_imports=["P196.FoldedDFAMonitor.Original196Filter2ExactTailBridge0001"];});
  control("import_inventory.json",v=>{v.source=clone(cfg.source);v.source_API=clone(cfg.rootAuthority);dependencyCounts(v);
    for(const row of dependencyRows)v.modules.push({module:row.module,source:row.source,object:row.object,
      source_path:rootBase+row.module.replace(/\./g,"/")+".lean",object_path:rootBase+row.module.replace(/\./g,"/")+".olean",
      imports:row.imports,accepted_authority:row.module===cfg.combinedAuthority.module?clone(cfg.combinedAuthority):clone(cfg.filterAuthority),
      restoration_locator:{kind:"git_blob",repository:"taco-jpg/p196-algorithm",commit:row.authority_commit,...row.object},acceptance_state:"GENUINE_ROOT_FULL_ACCEPTED"});
  });
  control("endpoint_plan.json",v=>{v.source=clone(cfg.source);v.endpoint_count=cfg.endpoints.length;v.endpoints=cfg.endpoints.map((name,index)=>({index,qualified_name:name,kind:"theorem",fresh_imported_audit_required:true,expected_exact_axiom_set:null}));v.accepted_source_API=clone(cfg.rootAuthority);v.independent_source_API=clone(cfg.peerAuthority);v.proof_scope=cfg.proof_scope;});
  program("require_dependency_FULL.py");
  control("source_materialization_contract.json",v=>{v.source=clone(cfg.source);v.source_API=clone(cfg.rootAuthority);v.independent_source_API=clone(cfg.peerAuthority);v.source_boundary_commit=cfg.source_commit;v.protected_before_source_paths=56;v.protected_after_source_paths=57;});
  program("install_new_source.py");
  program("restore_inputs.py");
  program("compile_new_module.py");
  program("official/run_same_object.py");
  const plan=control("plan.json",v=>{
    v.source=clone(cfg.source);v.source_boundary={commit:cfg.source_commit};
    v.Root_source_API=clone(cfg.rootAuthority);v.independent_source_API=clone(cfg.peerAuthority);
    v.endpoint_count=cfg.endpoints.length;v.endpoints=clone(cfg.endpoints);v.proof_scope=cfg.proof_scope;
    v.review_contracts.required_shared_values.proof_scope=cfg.proof_scope;
    v.status="FROZEN_UNIFORM_STRIP_PARITY_SCREEN_SOURCE_API_AND_ACCEPTED26_REVIEW_REQUIRED";
    dependencyCounts(v);dependencyCounts(v.review_contracts.required_shared_values);
    Object.assign(v,{restoration_paths:56,restoration_bodies:56,import_source_object_paths:52,compiler_protected_paths:57,official_base_protected_paths:58,checkout_payloads:33,checkout_payload_bytes:cfg.checkout.total_payload_bytes,checkout_payload_maximum_bytes:cfg.checkout.maximum_payload_bytes,checkout_tree:cfg.checkout.git_tree});
    Object.assign(v.review_contracts.required_shared_values,{restoration_paths:56,restoration_bodies:56,compiler_protected_paths:57,official_base_protected_paths:58,checkout_payload_count:33,checkout_payload_bytes:cfg.checkout.total_payload_bytes,current_filter_FULL_commit:cfg.filterAuthority.commit,current_filter_FULL_sha256:cfg.filterAuthority.sha256,current_combined_FULL_commit:cfg.combinedAuthority.commit,current_combined_FULL_sha256:cfg.combinedAuthority.sha256});
    v.frozen_controls["reference/Root_combined_FULL.json"]=input.combinedPin;
    v.frozen_controls["reference/Root_filter_FULL.json"]=input.filterPin;
    v.additional_accepted_FULL={combined:clone(cfg.combinedAuthority),filter:clone(cfg.filterAuthority)};
    v.source_authority_roles=clone(cfg.source_review_roles);
    v.branch=cfg.branch;v.workflow=cfg.workflow;v.job=cfg.job;
    v.branch_reuse=clone(cfg.branch_reuse);v.current_runtime_review_policy=cfg.current_runtime_review_policy;
    v.accepted_immediate_donor={operations_commit:cfg.donor.commit,Root_operations_commit:cfg.donor.Root_operations.commit,independent_operations_decoder_commit:cfg.donor.independent_operations.commit,actual_FULL:clone(cfg.donor.actual_FULL),accepted_current_comparisons:cfg.donor.comparisons,source_observations:cfg.donor.observations,unchanged_algorithms_adopted_without_replay:true,donor_actual_scope_not_reentered:true,endpoint_contract_change:"1_TO_1_EXACT_ENDPOINT"};
  });
  program("run_first_compile.py");
  control("transport/transport_plan.json");
  control("original_intake_contract.json");
  control("owned_decoder/actual_binding.template.json");
  control("templates/dispatch.json",v=>{v.controls_sha256=Object.fromEntries(Object.entries(plan.frozen_controls).map(([path,pin])=>[path,pin.sha256]));});
  control("templates/Root_compile_reservation.json");
  control("templates/Root_transport_reservation.json");
  program("workflow.yml.draft");
  control("materialization_contract.json",v=>{v.required_genuine_reviews=clone(plan.review_contracts);v.metadata_finalizer.function="finalizeOriginal196UniformStripParityScreenFirstCompile";v.branch_reuse=clone(cfg.branch_reuse);v.current_runtime_review_policy=cfg.current_runtime_review_policy;});
  control("metadata/finalization_API.json",v=>{v.function="finalizeOriginal196UniformStripParityScreenFirstCompile";v.endpoint_count=cfg.endpoints.length;v.ordered_endpoints=clone(cfg.endpoints);v.endpoint_contract_change="1_TO_1_EXACT_ENDPOINT";});
  control("source_only_boundary.json",v=>{v.source=clone(cfg.source);v.source_commit=cfg.source_commit;v.current_source_API=clone(cfg.rootAuthority);v.mathematical_claim=cfg.mathematical_scope;v.current_source_selection={commit:cfg.source_commit,...clone(cfg.source),exact_accepted_source_unchanged:true,runtime_source_edits:0,distinct_module_first_compile:true};});
  const controlPaths=input.controlPaths.concat(["metadata/finalization_API.json"]);
  const values=[],valueIndex=new Map(),records=[];
  function ref(v){const s=JSON.stringify(v);if(valueIndex.has(s))return valueIndex.get(s);const i=values.length;values.push(clone(v));valueIndex.set(s,i);return i;}
  function escape(k){return k.replace(/~/g,"~0").replace(/\//g,"~1");}
  function diff(a,b,path,ops){
    if(equal(a,b))return;
    if(a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b)||
      (Array.isArray(a)&&a.length!==b.length)||
      (!Array.isArray(a)&&!equal(Object.keys(a),Object.keys(b)))){
      ops.push({kind:"replace_exact_json_value",pointer:path,before:ref(a),after:ref(b)});return;
    }
    for(const k of Object.keys(a))diff(a[k],b[k],path+"/"+escape(k),ops);
  }
  function apply(root,op,inverse){
    const expected=values[inverse?op.after:op.before],replacement=values[inverse?op.before:op.after];
    if(op.pointer===""){if(!equal(root,expected))throw Error("Root JSON inverse selector");return clone(replacement);}
    const parts=op.pointer.slice(1).split("/").map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));
    let at=root;for(const k of parts.slice(0,-1))at=at[k];
    const key=parts.at(-1);if(!equal(at[key],expected))throw Error("JSON delta selector");
    at[key]=clone(replacement);return root;
  }
  for(const path of controlPaths){
    const a=JSON.parse(old[path]),newPath=rename(path),b=JSON.parse(output[newPath]),ops=[];
    diff(a,b,"",ops);
    let forward=clone(a);for(const op of ops)forward=apply(forward,op,false);
    let inverse=clone(b);for(const op of ops.slice().reverse())inverse=apply(inverse,op,true);
    function style(text,value){if(encode(value)===text)return"PRETTY_2_LF";if(JSON.stringify(value)+"\n"===text)return"COMPACT_LF";throw Error("Unsupported exact JSON serialization "+path);}
    const beforeStyle=style(old[path],a),afterStyle=style(output[newPath],b);
    const serial=(value,which)=>which==="PRETTY_2_LF"?encode(value):JSON.stringify(value)+"\n";
    if(serial(forward,afterStyle)!==output[newPath]||serial(inverse,beforeStyle)!==old[path])throw Error("Whole control serialization "+path);
    records.push({path:newPath,before_path:path,donor_commit:cfg.donor.commit,before:H.describe(old[path]),current:H.describe(output[newPath]),changed:old[path]!==output[newPath],before_serialization:beforeStyle,after_serialization:afterStyle,operations:ops,exact_forward:true,exact_inverse:true});
  }
  const derivation={schema:"p196.original196_uniform_strip_parity_screen0001.first_compile0001.program_derivations.v1",source_only:true,donor_commit:cfg.donor.commit,records:programs,program_count:programs.length,changed_program_count:programs.filter(x=>x.changed).length,operation_count:programs.reduce((n,x)=>n+x.operations.length,0),substitution_count:programs.reduce((n,x)=>n+x.operations.reduce((m,y)=>m+y.occurrences,0),0),all_forward_and_inverse_exact:true,subject_algorithm_changes:0,transport_algorithm_changes:0,endpoint_contract_change:"1_TO_1_EXACT_ENDPOINT",exact_single_endpoint_finalizer_guard:true,source_or_subject_calls:0};
  const controlDelta={schema:"p196.original196_uniform_strip_parity_screen0001.first_compile0001.control_delta.v2",source_only:true,donor_commit:cfg.donor.commit,records,values,value_references:"before/after index into values",root_pointer:"Empty string denotes whole JSON value; all other pointers use RFC6901 escaping",serialization:"Exact per-row before_serialization and after_serialization: PRETTY_2_LF or COMPACT_LF; immutable authority bodies are never rewritten.",control_count:records.length,changed_control_count:records.filter(x=>x.changed).length,pointer_change_count:records.reduce((n,x)=>n+x.operations.length,0),all_forward_inverse_whole_pins_exact:true,source_or_subject_execution:0};
  output["metadata/program_source_derivations.json"]=encode(derivation);
  output["metadata/exact_control_delta.json"]=encode(controlDelta);
  return{output,derivation,controlDelta,renamePairs,programs,controls:records,plan,endpoint_contract_change:"1_TO_1_EXACT_ENDPOINT",source_only:true,all_subject_calls:0};
}
