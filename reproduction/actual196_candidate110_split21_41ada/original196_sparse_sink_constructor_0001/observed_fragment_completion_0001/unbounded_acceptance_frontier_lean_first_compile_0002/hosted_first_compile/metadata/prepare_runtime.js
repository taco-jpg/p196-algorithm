function prepareUnboundedAcceptanceFrontierRepairRuntime0002(input,H){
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
    [oldPlan.branch_reuse.publication_parent,cfg.parent],
    [oldRoot.path,cfg.rootAuthority.path],[oldPeer.path,cfg.peerAuthority.path],
    [oldRoot.schema,cfg.rootAuthority.schema],[oldPeer.schema,cfg.peerAuthority.schema],
    [oldRoot.status,cfg.rootAuthority.status],[oldPeer.status,cfg.peerAuthority.status],
    [oldRoot.commit,cfg.rootAuthority.commit],[oldRoot.tree,cfg.rootAuthority.tree],
    [oldPeer.commit,cfg.peerAuthority.commit],[oldPeer.tree,cfg.peerAuthority.tree],
    [oldPlan.source_boundary.commit,cfg.source_commit],
    [oldPlan.endpoints[0],cfg.endpoint],
    ...cfg.scope_replacements
  ];  function rename(s){for(const[a,b]of renamePairs)if(a!==b)s=s.split(a).join(b);return s;}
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
  for(const a of [oldRoot,oldPeer])remember({bytes:a.bytes,sha256:a.sha256,git_blob:a.git_blob},{bytes:cfg.rootAuthority.bytes,sha256:cfg.rootAuthority.sha256,git_blob:cfg.rootAuthority.git_blob});
  put("reference/Root_target_source_API.json",input.rootRaw);
  put("reference/independent_target_source_API.json",input.peerRaw);
  output[cfg.source_path]=input.sourceRaw;
  if(!equal(H.describe(input.sourceRaw),cfg.source))throw Error("Exact accepted Lean body");
  function transform(v,key){
    if(Array.isArray(v)){
      if(equal(v,oldPlan.endpoints))return clone(cfg.endpoints);
      if(key==="endpoints"&&v.length===oldPlan.endpoint_count&&v.every((x,i)=>x&&x.qualified_name===oldPlan.endpoints[i])){
        return cfg.endpoints.map((name,index)=>({...clone(v[0]),index,qualified_name:name}));
      }
      return v.map(x=>transform(x));
    }
    if(v!==null&&typeof v==="object"){
      if(v.commit===oldRoot.commit&&v.selectors)return clone(cfg.rootAuthority);
      if(v.commit===oldPeer.commit&&v.selectors)return clone(cfg.peerAuthority);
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
    if(Object.hasOwn(cfg.scalar_overrides,key))return cfg.scalar_overrides[key];
    return v;
  }
  function control(path,mutate){
    const before=JSON.parse(old[path]);
    let value=transform(before);
    if(Object.hasOwn(cfg.control_replacements,path))value=transform(cfg.control_replacements[path]);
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
      edit(before,"import "+cfg.module+"\n\n"+cfg.endpoints.map(x=>"#print axioms "+x+"\n").join(""),1);
    }else{
      for(const[a,b]of renamePairs)edit(a,b);
      if(path==="require_dependency_FULL.py"){
        edit("ENDPOINTS = "+JSON.stringify(oldPlan.endpoints.map(rename)),
             "ENDPOINTS = "+JSON.stringify(cfg.endpoints),1);
      }
      for(const op of (cfg.program_edits[path]||[]))edit(op.from,op.to,op.occurrences);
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
  control("minimal_import_map.json");
  control("requirements.json");
  control("checkout_payload_index.json");
  control("compile_inputs/imports.json");
  control("compile_inputs/execution_inputs.json");
  control("target_binding.json",v=>{v.source=clone(cfg.source);v.source_commit=cfg.source_commit;v.source_byte_cap=cfg.source.bytes;v.Root_source_API=clone(cfg.rootAuthority);v.ordered_endpoints=clone(cfg.endpoints);});
  control("import_inventory.json",v=>{v.source=clone(cfg.source);v.source_API=clone(cfg.rootAuthority);});
  control("endpoint_plan.json",v=>{v.source=clone(cfg.source);v.endpoint_count=cfg.endpoints.length;v.endpoints=cfg.endpoints.map((qualified_name,index)=>({index,qualified_name,kind:"theorem",fresh_imported_audit_required:true,expected_exact_axiom_set:null}));v.accepted_source_API=clone(cfg.rootAuthority);v.independent_source_API=clone(cfg.peerAuthority);});
  program("require_dependency_FULL.py");
  control("source_materialization_contract.json",v=>{v.source=clone(cfg.source);v.source_API=clone(cfg.rootAuthority);v.independent_source_API=clone(cfg.peerAuthority);v.source_boundary_commit=cfg.source_commit;});
  program("install_new_source.py");
  program("restore_inputs.py");
  program("compile_new_module.py");
  program("official/run_same_object.py");
  const plan=control("plan.json",v=>{
    v.source=clone(cfg.source);v.source_boundary={commit:cfg.source_commit};
    v.Root_source_API=clone(cfg.rootAuthority);v.independent_source_API=clone(cfg.peerAuthority);
    v.endpoint_count=cfg.endpoints.length;v.endpoints=clone(cfg.endpoints);v.proof_scope=cfg.proof_scope;
    v.status="FROZEN_UF_RESERVED_BINDER_REPAIR0002_SOURCE_API_AND_ACCEPTED_CORE13";
    v.branch_reuse=clone(cfg.branch_reuse);
    v.accepted_donor=clone(cfg.donor);
    v.failed_predecessor=clone(cfg.failed_predecessor);
    v.repaired_source_delta=clone(cfg.source_delta);
    v.review_contracts.required_shared_values.current_scope=v.scope;
    v.review_contracts.required_shared_values.current_runtime_root=v.runtime_root;
    v.review_contracts.required_shared_values.all_restoration_paths_under_current_root=true;
    v.review_contracts.required_shared_values.all_execution_protection_paths_under_current_root=true;
    v.review_contracts.required_shared_values.reserved_binder_repair_only=true;
    v.review_contracts.required_shared_values.source_delta=clone(cfg.source_delta);
    v.accepted_immediate_donor={operations_commit:cfg.donor.commit,Root_operations_commit:cfg.donor.Root_operations.commit,independent_operations_decoder_commit:cfg.donor.independent_operations.commit,accepted_current_comparisons:cfg.donor.comparisons,source_observations:cfg.donor.observations,unchanged_algorithms_adopted_without_replay:true,donor_actual_scope_not_reentered:true,endpoint_contract_change:"THREE_ORDERED_ENDPOINTS_UNCHANGED_FROM_FAILED_SCOPE"};
  });
  program("run_first_compile.py");
  control("transport/transport_plan.json");
  control("original_intake_contract.json");
  control("owned_decoder/actual_binding.template.json");
  control("templates/dispatch.json",v=>{
    v.controls_sha256=Object.fromEntries(Object.entries(plan.frozen_controls).map(([p,pin])=>[p,pin.sha256]));
    if(v.operations_commit!==null||v.actual_candidate!==null||v.activation_authorized!==false)throw Error("Unreserved distinct dispatch");
  });
  control("templates/Root_compile_reservation.json");
  control("templates/Root_transport_reservation.json");
  program("workflow.yml.draft");
  control("materialization_contract.json",v=>{v.required_genuine_reviews=clone(plan.review_contracts);v.metadata_finalizer.function=cfg.finalizer_function;});
  control("metadata/finalization_API.json",v=>{v.function=cfg.finalizer_function;v.endpoint_count=cfg.endpoints.length;v.ordered_endpoints=clone(cfg.endpoints);v.endpoint_contract_change="THREE_ORDERED_ENDPOINTS_UNCHANGED_FROM_FAILED_SCOPE";});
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
    if(encode(forward)!==output[newPath]||encode(inverse)!==old[path])throw Error("Whole control serialization "+path);
    records.push({path:newPath,before_path:path,donor_commit:cfg.donor.commit,before:H.describe(old[path]),current:H.describe(output[newPath]),changed:old[path]!==output[newPath],operations:ops,exact_forward:true,exact_inverse:true});
  }
  const derivation={schema:"p196.original196_unbounded_acceptance_frontier0001.first_compile0002.program_derivations.v1",source_only:true,donor_commit:cfg.donor.commit,records:programs,program_count:programs.length,changed_program_count:programs.filter(x=>x.changed).length,operation_count:programs.reduce((n,x)=>n+x.operations.length,0),substitution_count:programs.reduce((n,x)=>n+x.operations.reduce((m,y)=>m+y.occurrences,0),0),all_forward_and_inverse_exact:true,subject_algorithm_changes:0,transport_algorithm_changes:0,endpoint_contract_change:"THREE_ORDERED_ENDPOINTS_UNCHANGED_FROM_FAILED_SCOPE",exact_three_endpoint_finalizer_guard:true,source_or_subject_calls:0};
  const controlDelta={schema:"p196.original196_unbounded_acceptance_frontier0001.first_compile0002.control_delta.v2",source_only:true,donor_commit:cfg.donor.commit,records,values,value_references:"before/after index into values",root_pointer:"Empty string denotes whole JSON value; all other pointers use RFC6901 escaping",serialization:"JSON.stringify(value,null,2)+LF",control_count:records.length,changed_control_count:records.filter(x=>x.changed).length,pointer_change_count:records.reduce((n,x)=>n+x.operations.length,0),all_forward_inverse_whole_pins_exact:true,source_or_subject_execution:0};
  output["metadata/program_source_derivations.json"]=encode(derivation);
  output["metadata/exact_control_delta.json"]=encode(controlDelta);
  return{output,derivation,controlDelta,renamePairs,programs,controls:records,plan,endpoint_contract_change:"THREE_ORDERED_ENDPOINTS_UNCHANGED_FROM_FAILED_SCOPE",source_only:true,all_subject_calls:0};
}
