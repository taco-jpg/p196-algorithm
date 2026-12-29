function prepareMarkerHostedControls(input,H) {
  "use strict";
  const {cfg,old,programs,oldPlan,oldManifest,sourceAPI}=input;
  const clone=x=>JSON.parse(JSON.stringify(x)),raw=x=>JSON.stringify(x,null,2)+"\n";
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const swaps=input.programSwaps.concat([
    [oldPlan.source_authority.constructor_source_commit,cfg.source_commit],
    [oldPlan.source_authority.Root_source_commit,cfg.root.commit],
    [oldPlan.source_authority.independent_source_commit,cfg.peer.commit]
  ]);
  const rename=s=>{for(const[a,b]of swaps)if(a!==b)s=s.split(a).join(b);return s;};
  const output={...programs},pins=new Map(),filePins=new Map();
  const register=(a,b)=>{if(a.sha256===b.sha256)return;const prior=pins.get(a.sha256);if(prior&&!same(prior.after,b))throw Error("Ambiguous current pin");pins.set(a.sha256,{before:a,after:b});};
  const currentPin=path=>filePins.get(path)||H.describe(output[path]);
  for(const row of oldManifest.current_metadata_and_aliases)filePins.set(row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
  for(const [path,text]of Object.entries(programs)){
    const beforePath=path.replace("marker_1_3_11_15_parity","symbol13_or14_parity");
    if(filePins.has(beforePath))register(filePins.get(beforePath),H.describe(text));
    filePins.set(path,H.describe(text));
  }
  for(const [path,record]of Object.entries(input.newReferenceBodies)){
    if(filePins.has(path))register(filePins.get(path),record.pin);
    filePins.set(path,record.pin);
  }
  function tr(v,key){
    if(Array.isArray(v)){if(key==="toggle_symbols")return[1,3,11,15];return v.map(x=>tr(x));}
    if(v&&typeof v==="object"){
      const out={};for(const[k,x]of Object.entries(v))out[rename(k)]=tr(x,k);
      const c=pins.get(v.sha256);if(c)for(const k of["bytes","sha256","git_blob"])if(Object.hasOwn(v,k))out[k]=c.after[k];
      return out;
    }
    if(typeof v==="string"){
      const c=pins.get(v);if(c)return c.after.sha256;
      for(const x of pins.values())if(v===x.before.git_blob)return x.after.git_blob;
      return rename(v);
    }
    return v;
  }
  function put(path,value){
    const text=typeof value==="string"?value:raw(value);
    if(Object.hasOwn(old,path))register(H.describe(old[path]),H.describe(text));
    output[path]=text;filePins.set(path,H.describe(text));return typeof value==="string"?null:value;
  }
  function control(path,change){
    const value=tr(JSON.parse(old[path]));if(change)change(value);
    return put(path,value);
  }
  const authority=control("source_authority_binding.json",v=>{
    v.constructor_source_commit=cfg.source_commit;v.constructor_source=clone(cfg.source);
    v.Root_source_commit=cfg.root.commit;v.Root_source_record=clone(cfg.root.pin);
    v.independent_source_commit=cfg.peer.commit;v.independent_source_record=clone(cfg.peer.pin);
    v.current_adapter={path:sourceAPI.source_path,...clone(cfg.source)};
    v.toggle_symbols=[1,3,11,15];v.state_encoding=sourceAPI.state_encoding;
  });
  control("input_descriptor.json");
  control("node_execution_contract.json");
  control("transport_intake_contract.json",v=>{v.source_origin.donor_operations_commit=cfg.donor.commit;v.source_origin.donor_Root_operations_commit=cfg.donor.Root_operations.commit;v.source_origin.exact_derivation=clone(cfg.program_derivation);});
  control("Root_execution_reservation.template.json");
  const materialization=control("candidate_materialization_contract.json",v=>{
    v.allowed_existing_path_replacements[0].expected_before_commit=cfg.closed_head;
    v.allowed_existing_path_replacements[0].expected_before=clone(cfg.closed_workflow);
    v.branch_reuse.expected_closed_head=cfg.closed_head;
    v.branch_reuse.old_run_id=cfg.closed_actual.run_id;
    v.branch_reuse.old_scope_closed_by_Root_DATA=cfg.closed_DATA.commit;
  });
  control("original_intake_contract.json",v=>{
    v.observer_source=currentPin("owned_result_reader/observe_pointer.js");
    v.reader_source=currentPin("owned_result_reader/read_manifest.js");
  });
  control("owned_result_reader/pointer_binding.template.json");
  control("owned_result_reader/reader_binding.template.json");
  control("owned_result_reader/binding_contract.json");
  put("predecessor_locator.json",old["predecessor_locator.json"]);
  const shared=tr(oldPlan.required_runtime_review_fields);
  Object.assign(shared,{
    constructor_source_commit:cfg.source_commit,constructor_source:clone(cfg.source),
    Root_constructor_source_commit:cfg.root.commit,Root_constructor_source_pin:clone(cfg.root.pin),
    Root_constructor_source_schema:cfg.root.schema,Root_constructor_source_status:cfg.root.status,
    independent_constructor_source_commit:cfg.peer.commit,independent_constructor_source_pin:clone(cfg.peer.pin),
    independent_constructor_source_schema:cfg.peer.schema,independent_constructor_source_status:cfg.peer.status,
    donor_operations_commit:cfg.donor.commit,Root_donor_operations_commit:cfg.donor.Root_operations.commit,
    Root_donor_operations_pin:clone(cfg.donor.Root_operations.pin),Root_donor_intake_pin:clone(cfg.donor.Root_intake.pin),
    retained_constructor_spans:clone(sourceAPI.retained_mathematical_spans),toggle_symbols:[1,3,11,15],
    state_encoding:sourceAPI.state_encoding,prior_closed_branch_head:cfg.closed_head,prior_workflow_pin:clone(cfg.closed_workflow)
  });
  const rf=tr(JSON.parse(old["review_fields.json"]));rf.required_fields=clone(shared);rf.required_field_count=Object.keys(shared).length;put("review_fields.json",rf);
  const plan=tr(oldPlan);
  plan.source_authority=authority;
  plan.required_runtime_review_fields=clone(shared);
  plan.authority_documents=cfg.authority_documents.map(clone);
  plan.frozen_files=oldPlan.frozen_files.map(r=>{
    const path=rename(r.path),p=currentPin(path);if(!p)throw Error("Missing frozen pin "+path);return{path,...clone(p)};
  });
  plan.computational_sources=oldPlan.computational_sources.map(r=>{const path=rename(r.path);return{path,...clone(currentPin(path))};});
  plan.input_descriptor=JSON.parse(output["input_descriptor.json"]);
  plan.candidate_materialization_contract=currentPin("candidate_materialization_contract.json");
  put("hosted_plan.json",plan);
  const recipe=tr(JSON.parse(old["owned_result_reader/expected_control_files_recipe.json"]));
  recipe.known_rows=oldPlan.frozen_files.map(r=>{const path=rename(r.path);return{path:"controls/"+path,...clone(currentPin(path))};});
  recipe.known_rows.push({path:"controls/hosted_plan.json",...clone(currentPin("hosted_plan.json"))});
  recipe.known_row_count=recipe.known_rows.length;recipe.exact_result_count=recipe.known_row_count+recipe.four_future_rows.length;
  put("owned_result_reader/expected_control_files_recipe.json",recipe);
  const controlPaths=["source_authority_binding.json","input_descriptor.json","node_execution_contract.json","transport_intake_contract.json","Root_execution_reservation.template.json","candidate_materialization_contract.json","original_intake_contract.json","owned_result_reader/pointer_binding.template.json","owned_result_reader/reader_binding.template.json","owned_result_reader/binding_contract.json","predecessor_locator.json","hosted_plan.json","review_fields.json","owned_result_reader/expected_control_files_recipe.json"];
  const values=[],indexes=new Map(),rows=[];
  const ref=v=>{const s=JSON.stringify(v);if(indexes.has(s))return indexes.get(s);const i=values.length;values.push(clone(v));indexes.set(s,i);return i;};
  const esc=k=>k.replaceAll("~","~0").replaceAll("/","~1");
  function diff(a,b,p,ops){
    if(same(a,b))return;
    if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b)||
      !same(Object.keys(a),Object.keys(b))){ops.push({pointer:p,before:ref(a),after:ref(b)});return;}
    for(const k of Object.keys(a))diff(a[k],b[k],p+"/"+esc(k),ops);
  }
  function apply(o,op,inv){
    const e=values[inv?op.after:op.before],r=values[inv?op.before:op.after];
    if(op.pointer===""){if(!same(o,e))throw Error("Root control before");return clone(r);}
    const keys=op.pointer.slice(1).split("/").map(k=>k.replaceAll("~1","/").replaceAll("~0","~"));let at=o;
    for(const k of keys.slice(0,-1))at=at[k];const k=keys.at(-1);if(!same(at[k],e))throw Error("Control before "+op.pointer);at[k]=clone(r);return o;
  }
  for(const path of controlPaths){
    const a=JSON.parse(old[path]),b=JSON.parse(output[path]),ops=[];diff(a,b,"",ops);
    let f=clone(a),i=clone(b);for(const op of ops)f=apply(f,op,false);for(const op of ops.slice().reverse())i=apply(i,op,true);
    if(raw(f)!==output[path]||raw(i)!==old[path])throw Error("Control inverse whole "+path);
    rows.push({path,donor:H.describe(old[path]),current:H.describe(output[path]),operations:ops,forward_exact:true,inverse_exact:true});
  }
  const delta={schema:"p196.original196.marker_1_3_11_15_parity_hosted0001.control_delta.v1",source_only:true,donor:cfg.donor.commit,rows,values,operations:rows.reduce((s,r)=>s+r.operations.length,0),documents:rows.length,value_references:"before/after index into values",serialization:"JSON.stringify(value,null,2)+LF",all_forward_inverse_exact:true,subject_calls:0};
  put("metadata/exact_control_derivation.json",delta);
  return{output,plan,shared,recipe,delta,controlPaths,filePins:Array.from(filePins),source_only:true,actual_calls:0};
}
