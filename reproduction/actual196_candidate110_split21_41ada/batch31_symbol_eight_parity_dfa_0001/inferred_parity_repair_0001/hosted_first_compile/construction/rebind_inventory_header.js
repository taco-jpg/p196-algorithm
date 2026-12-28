function rebindCanonicalInferredInventory(s,oldInventory,H,T){
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n";
 const out=clone(s),f=out.files,c=out.config,oldFiles=clone(s.files),oldConfig=clone(s.config);
 const put=(p,r)=>f[p]={raw:r,pin:H.pinText(r)},json=(p,v)=>put(p,j(v)),read=p=>JSON.parse(f[p].raw),desc=p=>({path:p,...f[p].pin});
 const inv=clone(oldInventory.data);inv.schema=c.base_schema+"-import-inventory-v1";inv.source_sha256=c.source.sha256;inv.source_bytes=c.source.bytes;inv.source_review_commit=c.source_API.commit;inv.Root_source_API_commit=c.Root_source_API.commit;
 if(JSON.stringify(inv.modules)!==JSON.stringify(oldInventory.data.modules))throw Error("Accepted module rows changed");
 put("history/authoring/source_inventory_header_before.json",oldInventory.raw);
 json("reference/accepted_source_inventory.json",inv);
 const newPin=f["reference/accepted_source_inventory.json"].pin;
 function rp(v){
  if(typeof v==="string"){if(v===oldInventory.pin.sha256)return newPin.sha256;if(v===oldInventory.pin.git_blob)return newPin.git_blob;return v;}
  if(Array.isArray(v))return v.map(rp);
  if(v&&typeof v==="object"){const n=Object.fromEntries(Object.entries(v).map(([k,x])=>[k===oldInventory.pin.sha256?newPin.sha256:k,rp(x)]));if(v.sha256===oldInventory.pin.sha256&&"bytes"in n)n.bytes=newPin.bytes;return n;}return v;
 }
 const req=rp(read("requirements.json"));req.required_bytes=req.destinations.reduce((n,x)=>n+x.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((n,x)=>n+x.bytes,0);json("requirements.json",req);
 const exe=read("compile_source/harness/execution_inputs.json");exe.requirements_sha256=f["requirements.json"].pin.sha256;exe.protected_files=req.destinations.map(({path,bytes,sha256})=>({path,bytes,sha256}));json("compile_source/harness/execution_inputs.json",exe);
 const idx=read("checkout_payload_index.json");idx.origin_requirements=clone(f["requirements.json"].pin);idx.requirements_sha256=f["requirements.json"].pin.sha256;idx.entries=Object.entries(req.contents).filter(([,x])=>x.kind==="git_blob").map(([sha256,x])=>({sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));idx.entry_count=idx.entries.length;idx.total_payload_bytes=idx.entries.reduce((n,x)=>n+x.bytes,0);idx.maximum_payload_bytes=Math.max(...idx.entries.map(x=>x.bytes));idx.direct_content_rows=idx.entry_count;idx.direct_content_bytes=idx.total_payload_bytes;idx.git_tree=T(idx.entries.map(x=>({path:x.sha256,mode:"100644",git_blob:x.git_blob})),H).tree;json("checkout_payload_index.json",idx);
 delete f["checkout_payloads/"+oldInventory.pin.sha256];f["checkout_payloads/"+newPin.sha256]=clone(f["reference/accepted_source_inventory.json"]);
 const checkout=read("checkout_transport_contract.json");Object.assign(checkout.checkout,{git_tree:idx.git_tree,unique_payloads:idx.entry_count,total_payload_bytes:idx.total_payload_bytes,maximum_payload_bytes:idx.maximum_payload_bytes,index:desc("checkout_payload_index.json")});checkout.requirements={path:"requirements.json",bytes:f["requirements.json"].pin.bytes,sha256:f["requirements.json"].pin.sha256};json("checkout_transport_contract.json",checkout);
 const protection=read("expected_official_protection_shape.json");protection.original_fixed_files=clone(exe.protected_files);protection.original_fixed_paths=exe.protected_files.map(x=>x.path);json("expected_official_protection_shape.json",protection);
 const contracts=read("acceptance_contracts.json");contracts.source_inventory={path:"reference/accepted_source_inventory.json",bytes:newPin.bytes,sha256:newPin.sha256};json("acceptance_contracts.json",contracts);
 const newStages=[];
 function patch(p,a,b,label,expected){
  if(a===b)return;
  const r=out.derivations.programs.find(x=>x.path===p),before=f[p],positions=[];let at=0;while((at=before.raw.indexOf(a,at))>=0){positions.push(at);at+=a.length;}
  if(positions.length!==expected)throw Error("Narrow propagation count "+p+" "+label+" "+positions.length);
  const op={before:a,after:b,label,count:positions.length,positions};r.operations.push(op);r.operation_count++;r.substitution_count+=positions.length;
  put(p,before.raw.split(a).join(b));r.current=clone(f[p].pin);out.programs[p]=clone(f[p]);newStages.push({path:p,before:before.pin,after:clone(f[p].pin),operation:op});
 }
 patch("compile_source/harness/compile_new_module.py",oldFiles["compile_source/harness/execution_inputs.json"].pin.sha256,f["compile_source/harness/execution_inputs.json"].pin.sha256,"Current source-inventory propagated protection digest",1);
 patch("restore_inputs.py",oldFiles["requirements.json"].pin.sha256,f["requirements.json"].pin.sha256,"Current source-inventory restoration digest",2);
 patch("restore_inputs.py",oldFiles["checkout_payload_index.json"].pin.sha256,f["checkout_payload_index.json"].pin.sha256,"Current inventory checkout index",1);
 patch("restore_inputs.py","CHECKOUT_INDEX_BYTES = "+oldFiles["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,"Current index size",1);
 patch("restore_inputs.py",s.plan.checkout_payload_tree,idx.git_tree,"Current inventory checkout tree",1);
 patch("restore_inputs.py","== "+s.plan.checkout_payload_bytes+" and","== "+idx.total_payload_bytes+" and","Current inventory checkout total",1);
 const cc=read("compile_source/first_compile_contract.json");for(const[k,p]of[["harness_sha256","compile_source/harness/compile_new_module.py"],["execution_inputs_sha256","compile_source/harness/execution_inputs.json"],["requirements_sha256","requirements.json"]])cc[k]=f[p].pin.sha256;json("compile_source/first_compile_contract.json",cc);out.compile_contract=cc;
 patch("install_new_source.py",oldFiles["compile_source/first_compile_contract.json"].pin.sha256,f["compile_source/first_compile_contract.json"].pin.sha256,"Current inventory compile contract",1);
 const plan=read("plan.json");plan.checkout_payload_bytes=idx.total_payload_bytes;plan.checkout_payload_tree=idx.git_tree;for(const[k,p]of Object.entries(out.plan_field_files))plan[k]=f[p].pin.sha256;
 plan.compile_source_files=Object.keys(f).filter(p=>p.startsWith("compile_source/")).sort().map(p=>({path:p.slice(15),...f[p].pin}));json("plan.json",plan);out.plan=plan;
 patch("run_first_compile.py",oldFiles["plan.json"].pin.sha256,f["plan.json"].pin.sha256,"Current header-binding final plan digest",1);
 out.derivations.operation_count=out.derivations.programs.reduce((n,x)=>n+x.operation_count,0);out.derivations.substitution_count=out.derivations.programs.reduce((n,x)=>n+x.substitution_count,0);json("metadata/program_source_derivations.json",out.derivations);
 const dispatch=read("metadata/named_dispatch_fields.json");for(const row of dispatch.bindings)if(row.path!=="source_manifest.json")row.identity=clone(f[row.path].pin);json("metadata/named_dispatch_fields.json",dispatch);out.dispatch=dispatch;
 const activation=read("activation_dispatch_contract.json");activation.bindings=clone(dispatch.bindings);json("activation_dispatch_contract.json",activation);
 const consumers=read("metadata/runtime_review_consumer_requirements.json");consumers.coordinator=desc("run_first_compile.py");json("metadata/runtime_review_consumer_requirements.json",consumers);
 out.counts.checkout_total_bytes=idx.total_payload_bytes;c.proposed_counts.checkout_total_bytes=idx.total_payload_bytes;json("metadata/current_construction_config.json",c);
 const scope=read("scope_and_acceptance_contract.json");scope.counts=clone(out.counts);json("scope_and_acceptance_contract.json",scope);out.scope=scope;
 const compat=read("metadata/compatibility_contracts.json");compat.source_inventory_header_rebound=true;compat.source_inventory=desc("reference/accepted_source_inventory.json");compat.accepted_module_rows_unchanged=true;json("metadata/compatibility_contracts.json",compat);out.compatibility=compat;
 const delta={schema:"p196.canonical_inferred_parity_repair1.source_inventory_header_rebinding.v1",status:"RESOLVED_PREPUBLICATION_CURRENT_HEADER_BINDING",before:oldInventory.pin,after:newPin,changed_fields:["schema","source_sha256","source_bytes","source_review_commit","Root_source_API_commit"],accepted_module_rows_unchanged:true,accepted_module_count:16,current_source:c.source,propagated_program_stages:newStages,source_predicate_calls:0,subject_calls:0,historical_original_retained_at:"history/authoring/source_inventory_header_before.json"};
 json("metadata/source_inventory_header_rebinding.json",delta);out.inventory_header_delta=delta;
 return out;
}
return rebindCanonicalInferredInventory;