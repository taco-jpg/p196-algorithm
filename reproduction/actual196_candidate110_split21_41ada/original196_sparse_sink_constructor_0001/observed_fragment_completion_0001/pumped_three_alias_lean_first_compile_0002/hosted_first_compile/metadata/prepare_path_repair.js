function preparePumpedPathRepairMetadata(input, describe) {
  "use strict";
  const old=input.raws, cfg=input.config;
  const encode=x=>JSON.stringify(x,null,2)+"\n";
  const clone=x=>JSON.parse(JSON.stringify(x));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const output={}, pins=new Map(), programs=[], controls=[];
  const scopes=cfg.scope_replacements;
  function rename(s){for(const[a,b]of scopes)if(a!==b)s=s.split(a).join(b);return s;}
  function record(path,raw){
    output[path]=raw;
    if(Object.hasOwn(old,path)){
      const a=describe(old[path]),b=describe(raw),previous=pins.get(a.sha256);
      if(previous&&!same(previous.after,b))throw Error("Conflicting before-image pin "+path);
      pins.set(a.sha256,{before:a,after:b,path});
    }
    return describe(raw);
  }
  function transform(v) {
    if(Array.isArray(v))return v.map(transform);
    if(v!==null&&typeof v==="object"){
      const change=typeof v.sha256==="string"?pins.get(v.sha256):null;
      const r={};for(const[k,x]of Object.entries(v))r[rename(k)]=transform(x);
      if(change)for(const k of ["bytes","sha256","git_blob"])if(Object.hasOwn(v,k))r[k]=change.after[k];
      return r;
    }
    if(typeof v==="string"){
      if(pins.has(v))return pins.get(v).after.sha256;
      for(const c of pins.values())if(v===c.before.git_blob)return c.after.git_blob;
      return rename(v);
    }
    return v;
  }
  function edits(before,after){
    const values=[],ops=[];
    const ref=v=>{const i=values.length;values.push(clone(v));return i;};
    const esc=k=>k.replace(/~/g,"~0").replace(/\//g,"~1");
    function walk(a,b,p){
      if(same(a,b))return;
      if(a===null||b===null||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b)||
        (Array.isArray(a)&&a.length!==b.length)||(!Array.isArray(a)&&!same(Object.keys(a),Object.keys(b)))){
        ops.push({pointer:p,before:ref(a),after:ref(b)});return;
      }
      for(const k of Object.keys(a))walk(a[k],b[k],p+"/"+esc(k));
    }
    function apply(root,op,inv){
      const expected=values[inv?op.after:op.before],next=values[inv?op.before:op.after];
      if(op.pointer===""){if(!same(root,expected))throw Error("Root delta");return clone(next);}
      const ks=op.pointer.slice(1).split("/").map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"));
      let at=root;for(const k of ks.slice(0,-1))at=at[k];
      const k=ks.at(-1);if(!same(at[k],expected))throw Error("Exact delta "+op.pointer);at[k]=clone(next);return root;
    }
    walk(before,after,"");
    let f=clone(before),b=clone(after);
    for(const op of ops)f=apply(f,op,false);
    for(const op of ops.slice().reverse())b=apply(b,op,true);
    if(!same(f,after)||!same(b,before))throw Error("JSON inverse");
    return {operations:ops,values,exact_forward:true,exact_inverse:true};
  }
  function control(path,mutate){
    const before=JSON.parse(old[path]);
    if(encode(before)!==old[path])throw Error("Donor canonical JSON "+path);
    const after=transform(before);
    if(mutate)mutate(after);
    const raw=encode(after),pin=record(path,raw),delta=edits(before,after);
    controls.push({path,before:describe(old[path]),current:pin,changed:raw!==old[path],...delta});
    return after;
  }
  function program(path,extra=[]){
    const before=old[path];if(typeof before!=="string")throw Error("Missing program "+path);
    let text=before;const operations=[];
    function replace(from,to,expected){
      if(from===to)return;
      const positions=[];let n=0;
      while(true){const p=text.indexOf(from,n);if(p<0)break;positions.push(p);n=p+from.length;}
      if(expected!==undefined&&positions.length!==expected)throw Error("Literal count "+path+" "+from);
      if(!positions.length)return;
      const beforePin=describe(text);
      text=text.split(from).join(to);
      operations.push({from,to,occurrences:positions.length,before_utf16_positions:positions,before:beforePin,after:describe(text)});
    }
    for(const[a,b]of scopes)replace(a,b);
    for(const c of pins.values()){replace(c.before.sha256,c.after.sha256);replace(c.before.git_blob,c.after.git_blob);}
    for(const op of extra)replace(op.from,op.to,op.count);
    let inv=text;
    for(const op of operations.slice().reverse()){
      const positions=op.before_utf16_positions.map((p,i)=>p+i*(op.to.length-op.from.length));
      for(let i=positions.length-1;i>=0;i--){const p=positions[i];if(inv.slice(p,p+op.to.length)!==op.to)throw Error("Inverse literal");inv=inv.slice(0,p)+op.from+inv.slice(p+op.to.length);}
      if(!same(describe(inv),op.before))throw Error("Inverse intermediate");
    }
    if(inv!==before)throw Error("Whole inverse "+path);
    programs.push({path,before:describe(before),current:record(path,text),changed:before!==text,operations,exact_forward:true,exact_inverse:true});
  }
  for(const p of ["helpers/restore_runtime_portable.py","helpers/download_bootstrap_artifacts.py","transport/observe_saved_original.js","AxiomAudit.lean.template","official/replay_owned_module.py","transport/decode_owned_directory.js","transport/emit_owned_directory.py","metadata/finalize_candidate.js"])program(p);
  control("minimal_import_map.json");
  control("requirements.json",v=>{
    if(v.destinations.length!==55)throw Error("55 restoration rows");
    for(const i of [52,53,54]){
      const expected=cfg.bad_root+cfg.tool_suffixes[i-52],replacement=cfg.new_root+cfg.tool_suffixes[i-52];
      if(v.destinations[i].path!==expected)throw Error("Exact escaped restoration row "+i);
      v.destinations[i].path=replacement;
    }
  });
  control("checkout_payload_index.json");
  control("compile_inputs/imports.json");
  control("compile_inputs/execution_inputs.json",v=>{
    if(v.protected_files.length!==55)throw Error("55 execution protections");
    for(const i of [52,53,54]){
      const expected=cfg.bad_root+cfg.tool_suffixes[i-52],replacement=cfg.new_root+cfg.tool_suffixes[i-52];
      if(v.protected_files[i].path!==expected)throw Error("Exact escaped execution row "+i);
      v.protected_files[i].path=replacement;
    }
  });
  control("target_binding.json");
  control("import_inventory.json");
  control("endpoint_plan.json");
  program("require_dependency_FULL.py");
  control("source_materialization_contract.json");
  program("install_new_source.py");
  program("restore_inputs.py",[{from:"CHECKOUT_INDEX_BYTES = "+describe(old["checkout_payload_index.json"]).bytes,to:"CHECKOUT_INDEX_BYTES = "+describe(output["checkout_payload_index.json"]).bytes,count:1}]);
  program("compile_new_module.py");
  program("official/run_same_object.py");
  const plan=control("plan.json",v=>{
    v.status="FROZEN_DISTINCT_PUMPED_PATH_REPAIR0002_PENDING_CURRENT_OPERATIONS_AND_ROOT_RESERVATION";
    v.branch_reuse=clone(cfg.branch_reuse);
    v.accepted_immediate_donor=clone(cfg.donor_acceptance);
    v.restoration_path_repair={id:"PUMPED-RESTORATION-PATH-S02",corrected_restoration_rows:[52,53,54],corrected_execution_rows:[52,53,54],old_scope:"CLOSED_FAILED_BEFORE_SOURCE_INSTALLATION",static_sufficient_defect:true,captured_error_does_not_identify_row:true,source_changed:false,imports_changed:false,resources_changed:false};
    v.review_contracts.required_shared_values.current_scope=v.scope;
    v.review_contracts.required_shared_values.current_runtime_root=v.runtime_root;
    v.review_contracts.required_shared_values.all_restoration_paths_under_current_root=true;
    v.review_contracts.required_shared_values.all_execution_protection_paths_under_current_root=true;
    v.review_contracts.required_shared_values.PUMPED_RESTORATION_PATH_S02_resolved=true;
    v.review_contracts.required_shared_values.closed_failed_predecessor=cfg.parent;
  });
  program("run_first_compile.py");
  control("transport/transport_plan.json");
  control("original_intake_contract.json");
  control("owned_decoder/actual_binding.template.json");
  control("templates/dispatch.json",v=>{
    v.controls_sha256=Object.fromEntries(Object.entries(plan.frozen_controls).map(([p,pin])=>[p,pin.sha256]));
    if(v.operations_commit!==null||v.actual_candidate!==null||v.activation_authorized!==false)throw Error("Unreserved dispatch");
  });
  control("templates/Root_compile_reservation.json");
  control("templates/Root_transport_reservation.json");
  program("workflow.yml.draft");
  control("materialization_contract.json",v=>{v.required_genuine_reviews=clone(plan.review_contracts);});
  control("metadata/finalization_API.json",v=>{v.endpoint_contract_change="FOUR_ENDPOINTS_UNCHANGED_FROM_FAILED_SCOPE";});
  control("source_only_boundary.json",v=>{v.old_scopes="All earlier scopes, including failed Pumped compile0001 run52489730605, remain closed. This distinct repair0002 has no subject or intake entry.";v.current_source_selection.distinct_module_first_compile=true;});
  return {output,programs,controls,pin_changes:Array.from(pins.values()),plan,source_only:true,source_or_subject_calls:0,metadata_finalizer_calls:0};
}
