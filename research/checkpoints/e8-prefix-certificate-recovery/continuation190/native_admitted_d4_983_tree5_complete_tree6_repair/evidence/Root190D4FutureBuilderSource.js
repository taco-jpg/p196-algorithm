function makeFullD4Builder(frozen,U) {
  const clone=x=>JSON.parse(JSON.stringify(x)), canon=x=>JSON.stringify(U.canon(x));
  const pin=p=>({git_blob:p?.git_blob||p?.git_blob_sha,bytes:p?.bytes,sha256:p?.sha256});
  const equalPin=(a,b)=>canon(pin(a))===canon(pin(b));
  const fixed={
    graph:{git_blob:"ca9caf54189a227492b5d7aeb96e2550b476c55b",bytes:3491689,sha256:"8218013440eeee7af7b49e0ea30abe1d969ce17caba8ceabfccab216756c4af0"},
    inventory:{git_blob:"2363e4f5518ed17b48acaf13cbba25b33fdb614a",bytes:1294230,sha256:"6619aec9f720f09b3daa66e20e974c63b8acba8e14a7c947138f81bbc0302045"},
    current_map:{git_blob:"07696c834aae368f38359263144bd78ade0069d4",bytes:1114912,sha256:"9160b7a8a5d936e51a7bf478f2e5bd2586513b4654f1bf8d4af9dea82b81e158"},
    current_adoption:{git_blob:"3753e28b4968ff26f7ddce2ff8d6b48b57e6e4f8",bytes:61777,sha256:"c73a0856ea1da568467fa4b038ec9109a273df6fbb895bef6296b4731fd6891c"},
    prefix27:{git_blob:"bcfe8d59306915064bfc83c7a08ad9f5c3906675",bytes:1924307,sha256:"f2a54663d9cac6bd4c6a5ca34ea00af1cb3b872a717dd1dbaa27b3b729176657"},
    source:{git_blob:"b52fef766bce59380ebdbf6a8996b97515591dd7",bytes:57132,sha256:"e04dfcce6908e0b654b3323998f60712696b55a3c5040a8bcc1170f1c1ce6840"},
    plan:{git_blob:"03930543325c416413a7c33adbd410c048d30428",bytes:635723,sha256:"97626f184e529efb3634bf7f443306bec585518797361709934b6129cddf65f9"},
    workflow:{git_blob:"8eee61c9975ae595e3aea6500d97987c65beecfa",bytes:19481,sha256:"56b387468bda83e3d5fcbac8e09b8660f26bdf783ecf447752bc51413b8064d6"},
    bootstrap:{git_blob:"7db27feb138ed628ace38b5ddabcffb48559d56c",bytes:13545,sha256:"05f1db6053d8d842bce95c384ecd198ea8327ddc8d982f4a4c81ba1ee130f38a"}
  };
  for(const [k,p]of Object.entries(fixed))if(typeof frozen[k]!=="string"||!equalPin(U.textPin(frozen[k]),p))throw Error("Frozen input identity: "+k);
  const graph=JSON.parse(frozen.graph),inventory=JSON.parse(frozen.inventory),current=JSON.parse(frozen.current_map),currentAdoption=JSON.parse(frozen.current_adoption),completion=JSON.parse(frozen.prefix27),basePlan=JSON.parse(frozen.plan);
  const source=frozen.source,workflow=frozen.workflow,bootstrap=frozen.bootstrap;
  if(graph.accepted_providers.length!==1008||graph.pending_exact_modules.length!==1299||graph.direct_range_selection.length!==233||graph.full_future_provider_order.length!==2307||graph.checks.some(c=>c.pass!==true))throw Error("Closed233/2307 graph required");
  if(current.status!=="ROOT_ADMITTED_ORIGINAL_NATIVE_RANGES"||current.records.length!==108||currentAdoption.status!=="ADOPTED_NEW_ORIGINAL_NATIVE_D4_INTERVAL"||!equalPin(currentAdoption.exact_provider_map,fixed.current_map))throw Error("Root913 admission required");
  const targets=new Map(inventory.source_records.map(r=>[r.module,r]));
  if(targets.size!==1299)throw Error("Frozen1299 targets");
  const base=new Map(graph.accepted_providers.map(r=>[r.module,clone(r)]));
  for(const r of completion.records){const old=base.get(r.module);if(!old||!equalPin(r.source,old.source)||!equalPin(r.object,old.object)||canon(r.imports)!==canon(old.imports))throw Error("Prefix27 custody identity");old.physical_custody=clone(r.physical_custody);old.metadata_completion=fixed.prefix27;}
  const order=graph.full_future_provider_order,allowedRuntime=new Set(["Std","Lean.PrivateName"]);
  const pending=new Map(graph.pending_exact_modules.map(r=>[r.module,r]));
  if(new Set(order).size!==2307||order.some(m=>!base.has(m)&&!pending.has(m)))throw Error("Original full order");
  const directImports=source.split("\n").filter(s=>s.startsWith("import ")).flatMap(s=>s.trim().split(/\s+/).slice(1));
  const module="P196.NeutralNineCap.RangeAssemblies.DepthFourSource";
  const endpoints=["NeutralNineCap.RangeAssemblies.DepthFourSource.full_range","NeutralNineCap.RangeAssemblies.DepthFourSource.full_fin"];
  if(directImports.length!==235||graph.direct_range_selection.some(r=>!directImports.includes(r.module))||base.has(module)||pending.has(module))throw Error("Original consumer import selection");
  const selection={module,short:"DepthFourSourceFull",relative:"P196/NeutralNineCap/RangeAssemblies/DepthFourSource.lean",source_pin:fixed.source,endpoints};
  const validPin=p=>{const q=pin(p);if(!/^[0-9a-f]{40}$/.test(q.git_blob)||!Number.isSafeInteger(q.bytes)||q.bytes<0||q.bytes>67108864||!/^[0-9a-f]{64}$/.test(q.sha256))throw Error("Invalid original byte identity");return q;};
  const objectDescriptor=(r)=>{
    const o=r.object,q=validPin(o),out={...clone(o),module:r.module,kind:"object",relative:"objects/"+r.module.replaceAll(".","/")+".olean",...q};
    if(o.raw_parts&&o.packed_transport)throw Error("Ambiguous object transport");
    if(o.raw_parts){
      if(o.whole_git_blob_created!==false||o.whole_git_blob_request_forbidden!==true||!Array.isArray(o.raw_parts)||o.raw_parts.length<1||o.raw_parts.length>256)throw Error("Raw object custody");
      let offset=0;for(const p of o.raw_parts){if(canon(Object.keys(p).sort())!==canon(["bytes","git_blob","offset","sha256"])||p.offset!==offset||p.bytes<=0)throw Error("Raw part shape or offset");validPin(p);offset+=p.bytes;}if(offset!==q.bytes)throw Error("Raw part total");
    }
    if(o.packed_transport){const p=o.packed_transport;validPin(p);if(p.raw_parts||p.packed_transport||o.whole_git_blob_request_forbidden!==true)throw Error("Packed object custody");}
    if(o.whole_git_blob_request_forbidden&&!o.raw_parts&&!o.packed_transport)throw Error("Forbidden logical object has no transport");
    if(o.representation&&!o.raw_parts&&!o.packed_transport)throw Error("Unresolved object representation");
    return out;
  };
  const frozenPacked=[...base.values()].filter(r=>r.object.packed_transport),frozenRaw=[...base.values()].filter(r=>r.object.raw_parts);
  if(frozenPacked.length!==35||frozenRaw.length!==4)throw Error("Original transport counts");
  const validateOverlay=r=>{
    const t=targets.get(r.module),n=pending.get(r.module);
    if(!t||!n||!equalPin(r.source,t.source_pin)||!equalPin(r.source,n.source_pin)||canon(r.imports)!==canon(t.original_source_record.imports)||canon(r.imports)!==canon(n.imports)||canon(r.endpoints)!==canon(t.endpoints))throw Error("Exact original pending source/interface: "+r.module);
    if(r.acceptance?.status!=="ROOT_ADMITTED_ORIGINAL_STRICT_REPLAY_IMPORTED_FULL_TYPE"||r.acceptance.run!==52512548247||r.acceptance.group!==t.group||r.acceptance.sequence!==t.sequence)throw Error("Actual Root-admitted provider required");
    validPin(r.acceptance.original_audit);validPin(r.acceptance.original_result);
    if(!/^[0-9a-f]{40}$/.test(r.acceptance.original_publication?.commit))throw Error("Original publication binding");
    const rg=t.original_source_record.range,expected=t.endpoints[0]+" (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) : P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) "+rg.start+" "+rg.count;
    if(r.full_imported_type.replace(/\s+/g," ").trim()!==expected||canon(r.range)!==canon(rg)||!Array.isArray(r.axioms)||r.axioms.some(x=>!["propext","Classical.choice","Quot.sound"].includes(x)))throw Error("Exact imported type/range/axioms");
    const phys=r.physical_published_bindings;if(!Array.isArray(phys)||phys.length!==2)throw Error("Physical pair binding");
    for(const [kind,p]of [["source",r.source],["object",r.object]]){const e=phys.find(x=>x.path.endsWith(kind==="source"?".lean":".olean"));if(!e||e.entry?.sha!==(p.git_blob||p.git_blob_sha)||e.entry?.size!==p.bytes||!equalPin(e.original_manifest_descriptor,p)||!/^[0-9a-f]{40}$/.test(e.commit))throw Error("Physical "+kind);}
    objectDescriptor(r);
  };
  for(const r of current.records)validateOverlay(r);
  function prepare(additions=[]){
    if(!Array.isArray(additions))throw Error("Ordered Root adoption chain required");
    let lastMap=clone(current),lastMapPin=fixed.current_map,lastAdoptionPin=fixed.current_adoption;
    const admissions=[{map:lastMapPin,adoption:lastAdoptionPin}];
    for(const a of additions){
      if(typeof a.map_text!=="string"||typeof a.adoption_text!=="string"||!equalPin(U.textPin(a.map_text),validPin(a.map_pin))||!equalPin(U.textPin(a.adoption_text),validPin(a.adoption_pin)))throw Error("Additional immutable Root authority identity");
      const m=JSON.parse(a.map_text),ad=JSON.parse(a.adoption_text);
      if(m.status!=="ROOT_ADMITTED_ORIGINAL_NATIVE_RANGES"||ad.status!=="ADOPTED_NEW_ORIGINAL_NATIVE_D4_INTERVAL"||m.run!==52512548247||ad.run_id!==52512548247||!equalPin(m.initial805_provider_graph,fixed.graph)||!equalPin(ad.initial805_provider_graph,fixed.graph)||!equalPin(m.previous_provider_map,lastMapPin)||!equalPin(m.prior_root_adoption,lastAdoptionPin)||!equalPin(ad.prior_adoption,lastAdoptionPin)||!equalPin(ad.exact_provider_map,a.map_pin))throw Error("Root adoption chain discontinuity");
      if(m.records.length<=lastMap.records.length||m.count!==m.records.length||ad.records.length!==m.records.length-lastMap.records.length)throw Error("Actual positive admitted delta required");
      const oldByName=new Map(lastMap.records.map(r=>[r.module,r])),all=new Map(m.records.map(r=>[r.module,r]));if(all.size!==m.records.length)throw Error("Duplicate admitted module");
      for(const [name,r]of oldByName)if(canon(all.get(name))!==canon(r))throw Error("Prior admitted record changed");
      const fresh=m.records.filter(r=>!oldByName.has(r.module));for(const r of fresh){validateOverlay(r);const x=ad.records.find(z=>z.module===r.module);if(!x||!equalPin(x.source,r.source)||!equalPin(x.object,r.object)||x.endpoint!==r.endpoints[0]||canon(x.range)!==canon(r.range))throw Error("Root delta record mismatch");}
      lastMap=m;lastMapPin=pin(a.map_pin);lastAdoptionPin=pin(a.adoption_pin);admissions.push({map:lastMapPin,adoption:lastAdoptionPin});
    }
    const overlay=new Map(lastMap.records.map(r=>[r.module,r])),records=[],missing=[],files=[],names=new Set(),checks=[];
    for(const name of order){
      const r=base.get(name)||overlay.get(name);
      if(!r){const n=pending.get(name);missing.push({module:name,source:n.source_pin,imports:n.imports,group:n.group,sequence:n.sequence});continue;}
      const sourcePin=validPin(r.source),object=objectDescriptor(r),source={...clone(r.source),module:name,kind:"source",relative:"sources/"+name.replaceAll(".","/")+".lean",...sourcePin};
      if(names.has(name))throw Error("Duplicate ready pair");names.add(name);
      files.push(source,object);records.push({module:name,imports:clone(r.imports),source,object,acceptance:base.has(name)?{authority:r.acceptance_authority,admitted_ledger:r.admitted_ledger}:clone(r.acceptance),physical_custody:clone(r.physical_custody||r.physical_published_bindings||null)});
      checks.push({check:"Exact admitted pair and original transport: "+name,pass:true});
    }
    for(const r of records)for(const d of r.imports)if(!names.has(d)&&!allowedRuntime.has(d))throw Error("Ready provider has unresolved import: "+r.module+" -> "+d);
    const direct=graph.direct_range_selection.map(r=>({module:r.module,endpoint:r.endpoint,range:r.range,admitted:names.has(r.module)})),readyDirect=direct.filter(r=>r.admitted).length;
    for(const r of frozenPacked)if(canon(records.find(x=>x.module===r.module)?.object.packed_transport)!==canon(r.object.packed_transport))throw Error("Original packed transport changed");
    for(const r of frozenRaw)if(canon(records.find(x=>x.module===r.module)?.object.raw_parts)!==canon(r.object.raw_parts))throw Error("Original raw parts changed");
    const readiness=missing.length===0&&readyDirect===233&&records.length===2307&&directImports.every(x=>names.has(x)||allowedRuntime.has(x));
    return clone({schema:"p196.root190.full-d4-exact-restore-preparation.v1",status:readiness?"ALL_ORIGINAL_PROVIDERS_ADMITTED_PENDING_FINAL_CONTROL_REVIEW":"HELD_PENDING_ACTUAL_ORIGINAL_PROVIDERS",original_graph:fixed.graph,source_inventory:fixed.inventory,consumer_source:fixed.source,consumer_imports:directImports,consumer_endpoints:endpoints,current_root_admission:lastAdoptionPin,current_provider_map:lastMapPin,admission_chain:admissions,records,files,total_bytes:files.reduce((n,f)=>n+f.bytes,0),ready_modules:records.length,required_modules:2307,direct_ranges:direct,ready_direct_ranges:readyDirect,required_direct_ranges:233,missing,readiness,packed_objects:records.filter(r=>r.object.packed_transport).map(r=>({module:r.module,object:r.object})),raw_part_objects:records.filter(r=>r.object.raw_parts).map(r=>({module:r.module,object:r.object})),source_selection_metadata:[selection],checks,old_compile:0,old_replay:0,native_calls:0,original_artifact_requests:0,source_changes:0,new_Lean_sources:0,full_D4_accepted:false,HeadRigid7_accepted:false,P196:"UNRESOLVED"});
  }
  function ready(additions=[]){
    const r=prepare(additions);
    if(!r.readiness||r.missing.length||r.ready_modules!==2307||r.ready_direct_ranges!==233||r.files.length!==4614)throw Error("Every actual233 public provider and its complete2307 import closure must be Root-admitted before restoration/activation output");
    const restoration={schema:"p196.root190.full-d4-complete-original-restoration.v1",status:"EXACT_ROOT_ADMITTED_SOURCE_OBJECT_PAIRS",original_graph:fixed.graph,current_root_admission:r.current_root_admission,current_provider_map:r.current_provider_map,files:r.files,total_bytes:r.total_bytes,raw_part_objects:r.raw_part_objects,packed_objects:r.packed_objects,old_compile:0,old_replay:0,original_artifact_requests:0};
    const restorationText=JSON.stringify(restoration)+"\n";
    return {preparation:r,restoration,restorationText,restorationPin:U.textPin(restorationText),selection:clone(selection)};
  }
  function controls(additions,restorePin,sourceCheckpoint){
    const r=ready(additions);
    if(!equalPin(r.restorationPin,restorePin)||!/^[0-9a-f]{40}$/.test(sourceCheckpoint))throw Error("Exact published restoration and source checkpoint required");
    const plan=clone(basePlan);plan.source_checkpoint=sourceCheckpoint;plan.restore_plan=pin(restorePin);plan.restored_modules=2307;plan.restored_files=4614;plan.restored_bytes=r.restoration.total_bytes;plan.groups={d4full:[r.selection]};
    plan.activation_preflight={status:"COMPLETE_ORIGINAL_FULL_D4_SELECTION_PENDING_ROOT_CONTROL_REVIEW",original_graph:fixed.graph,source_inventory:fixed.inventory,current_root_admission:r.preparation.current_root_admission,current_provider_map:r.preparation.current_provider_map,all233_actual_public_providers_admitted:true,complete2307_import_closure:true,selected_original_sources:1,principal_endpoints:2,source_changes:0,new_Lean_sources:0,source_checkpoint_physical_binding_pending:true,root_lease_and_current_D4_terminal_check_required:true,control_review_pending:true,closed_controller08:basePlan.controller,unchanged_gate:basePlan.gate,per_proof_limits_unchanged:true,original_artifact_requests:0,old_compile:0,old_replay:0,P196:"UNRESOLVED"};
    const planText=JSON.stringify(plan)+"\n",p=U.textPin(planText),planPin={git_blob_sha:p.git_blob,bytes:p.bytes,sha256:p.sha256};
    const oldControls=JSON.stringify({"plan.json":{git_blob_sha:fixed.plan.git_blob,bytes:fixed.plan.bytes,sha256:fixed.plan.sha256},"controller.py":basePlan.controller,"gate.py":basePlan.gate}),newControls=JSON.stringify({"plan.json":planPin,"controller.py":basePlan.controller,"gate.py":basePlan.gate});
    const once=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Unique control replacement");return s.replace(a,b);};
    const oldMatrix="cohort: ["+Object.keys(basePlan.groups).join(", ")+"]",newMatrix="cohort: [d4full]";
    let w=once(workflow,oldControls,newControls),b=once(bootstrap,oldControls,newControls);
    w=once(w,"P196_PLAN_SHA256: '"+fixed.plan.sha256+"'","P196_PLAN_SHA256: '"+planPin.sha256+"'");
    w=once(w,oldMatrix,newMatrix);w=once(w,"max-parallel: 3","max-parallel: 1");
    let inverse=once(w,"max-parallel: 1","max-parallel: 3");inverse=once(inverse,newMatrix,oldMatrix);inverse=once(inverse,"P196_PLAN_SHA256: '"+planPin.sha256+"'","P196_PLAN_SHA256: '"+fixed.plan.sha256+"'");inverse=once(inverse,newControls,oldControls);
    if(inverse!==workflow||once(b,newControls,oldControls)!==bootstrap)throw Error("Whole control inverse");
    const lines=w.split("\n"),start=lines.indexOf("          #!/usr/bin/env python3"),end=lines.indexOf("          PY",start);
    if(start<0||end<0||lines.slice(start,end).map(x=>x.startsWith("          ")?x.slice(10):x).join("\n")+"\n"!==b)throw Error("Embedded bootstrap identity");
    return {plan,planText,planPin,workflowText:w,workflowPin:U.textPin(w),bootstrapText:b,bootstrapPin:U.textPin(b),whole_inverse_verified:true,unchanged_controller:basePlan.controller,unchanged_gate:basePlan.gate,unchanged_runtime:basePlan.runtime,unchanged_limits:basePlan.limits,unchanged_concurrency:"e8-root190-d4-exclusive",native_calls:0,requires_final_independent_control_review:true,requires_Root_source_checkpoint_binding_and_lease:true};
  }
  return {prepare,ready,controls};
}
