function bindCanonicalInferredImportHeader(s,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n",o=clone(s),f=o.files,c=o.config;
 const put=(p,r)=>f[p]={raw:r,pin:H.pinText(r)},json=(p,v)=>put(p,j(v)),read=p=>JSON.parse(f[p].raw);
 const ip="compile_source/harness/import_inventory.json",before=clone(f[ip]),inv=read(ip);
 inv.schema=c.base_schema+"-import-inventory-v1";inv.source_sha256=c.source.sha256;inv.source_bytes=c.source.bytes;inv.source_inventory_sha256=f["reference/accepted_source_inventory.json"].pin.sha256;
 put("history/authoring/import_inventory_header_before.json",before.raw);json(ip,inv);
 const stages=[];
 function patch(p,a,b,label){
  if(a===b)return;const before=clone(f[p]),pos=before.raw.indexOf(a);if(pos<0||before.raw.indexOf(a,pos+a.length)>=0)throw Error("Unique digest propagation "+p);
  const op={before:a,after:b,label,count:1,positions:[pos]},r=o.derivations.programs.find(x=>x.path===p);r.operations.push(op);r.operation_count++;r.substitution_count++;
  put(p,before.raw.replace(a,b));r.current=clone(f[p].pin);o.programs[p]=clone(f[p]);stages.push({path:p,before:before.pin,after:f[p].pin,operation:op});
 }
 const exOld=clone(f["compile_source/harness/execution_inputs.json"]),exe=read("compile_source/harness/execution_inputs.json");exe.import_inventory_sha256=f[ip].pin.sha256;json("compile_source/harness/execution_inputs.json",exe);
 patch("compile_source/harness/compile_new_module.py",exOld.pin.sha256,f["compile_source/harness/execution_inputs.json"].pin.sha256,"Current import-inventory header execution digest");
 const ccOld=clone(f["compile_source/first_compile_contract.json"]),cc=read("compile_source/first_compile_contract.json");cc.inventory_sha256=f[ip].pin.sha256;cc.execution_inputs_sha256=f["compile_source/harness/execution_inputs.json"].pin.sha256;cc.harness_sha256=f["compile_source/harness/compile_new_module.py"].pin.sha256;json("compile_source/first_compile_contract.json",cc);o.compile_contract=cc;
 patch("install_new_source.py",ccOld.pin.sha256,f["compile_source/first_compile_contract.json"].pin.sha256,"Current import-inventory compile contract");
 const oldPlan=clone(f["plan.json"]),plan=read("plan.json");for(const[k,p]of Object.entries(o.plan_field_files))plan[k]=f[p].pin.sha256;plan.compile_source_files=Object.keys(f).filter(p=>p.startsWith("compile_source/")).sort().map(p=>({path:p.slice(15),...f[p].pin}));json("plan.json",plan);o.plan=plan;
 patch("run_first_compile.py",oldPlan.pin.sha256,f["plan.json"].pin.sha256,"Final coherent inventory-header plan digest");
 o.derivations.operation_count=o.derivations.programs.reduce((n,x)=>n+x.operation_count,0);o.derivations.substitution_count=o.derivations.programs.reduce((n,x)=>n+x.substitution_count,0);json("metadata/program_source_derivations.json",o.derivations);
 const dispatch=read("metadata/named_dispatch_fields.json");for(const row of dispatch.bindings)if(row.path!=="source_manifest.json")row.identity=clone(f[row.path].pin);json("metadata/named_dispatch_fields.json",dispatch);o.dispatch=dispatch;
 const ac=read("activation_dispatch_contract.json");ac.bindings=clone(dispatch.bindings);json("activation_dispatch_contract.json",ac);
 const rc=read("metadata/runtime_review_consumer_requirements.json");rc.coordinator={path:"run_first_compile.py",...f["run_first_compile.py"].pin};json("metadata/runtime_review_consumer_requirements.json",rc);
 const readiness=read("metadata/current_dependency_readiness.json");readiness.import_inventory={path:ip,...f[ip].pin};json("metadata/current_dependency_readiness.json",readiness);
 const delta={schema:"p196.canonical_inferred_parity_repair1.import_inventory_header_binding.v1",status:"RESOLVED_PREPUBLICATION_CURRENT_HEADER_BINDING",before:before.pin,after:f[ip].pin,changed_fields:["schema","source_sha256","source_bytes","source_inventory_sha256"],module_rows_unchanged:JSON.stringify(JSON.parse(before.raw).modules)===JSON.stringify(inv.modules),strict_empty_pending_array_preserved:Array.isArray(inv.pending_full_dependency_modules)&&inv.pending_full_dependency_modules.length===0,propagated_program_stages:stages,subject_calls:0};
 if(!delta.module_rows_unchanged||!delta.strict_empty_pending_array_preserved)throw Error("Module or pending-array data changed");
 json("metadata/import_inventory_header_binding.json",delta);o.import_inventory_header_delta=delta;
 return o;
}
return bindCanonicalInferredImportHeader;