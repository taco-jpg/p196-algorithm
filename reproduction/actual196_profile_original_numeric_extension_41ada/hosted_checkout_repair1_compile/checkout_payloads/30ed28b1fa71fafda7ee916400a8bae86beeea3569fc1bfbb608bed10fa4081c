export function prepareActualBinding(I, H, bytes) {
  const R="/workspace/scratch/41adaf5a294f", groupNames=["z","route","cutoff"];
  const keys=["primary","official","invocation","compile","compiler_log","kernel_log","audit_log","audit_query"];
  let checks=0;
  const need=(ok,message)=>{checks++;if(!ok)throw new Error(message);};
  const clone=x=>JSON.parse(JSON.stringify(x));
  const canon=x=>JSON.stringify(Array.isArray(x)?x.map(y=>JSON.parse(canon(y))):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))])):x);
  const same=(x,y)=>canon(x)===canon(y), dump=x=>JSON.stringify(x,null,2)+"\n";
  const J=p=>JSON.parse(I.files[p]), fixed=clone(I.files), files=clone(I.files);
  const original=J("history/root_compile_boundary/import_inventory.unbound.json");
  const inventory=clone(original), binding=J("dependency_binding.unbound.json"), contracts=J("acceptance_contracts.json");
  const protectedMap={}, origins={}, pairs={}, reports={};
  function add(records,origin) {
    for(const [name,pin] of Object.entries(records)) {
      need(typeof name==="string"&&/^[0-9a-f]{64}$/.test(pin),"Protected identity");
      const path=name.startsWith("/")?name:R+"/"+name;
      need(path.startsWith(R+"/")&&!path.includes("\\")&&!path.split("/").some(x=>x==="."||x==="..")&&!path.includes("//"),"Canonical protected path");
      need(!(path in protectedMap)||protectedMap[path]===pin,"Shared protected path conflict: "+path);
      protectedMap[path]=pin;(origins[path]??=[]).push(origin);
    }
  }
  function audited(raw, expected) {
    const pattern=/\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*/gy;
    let pos=0;const out={},order=[];
    while(pos<raw.length) {
      pattern.lastIndex=pos;const m=pattern.exec(raw);need(m&&m.index===pos,"Exact ordered audit record");
      const name=m[1], ax=m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean);
      need(!(name in out)&&new Set(ax).size===ax.length&&ax.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"Allowed unique audit");
      out[name]=ax;order.push(name);pos=pattern.lastIndex;
    }
    need(same(order,expected),"Ordered endpoint list");return out;
  }
  const compiler="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023";
  const checker="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9";
  const helper="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c";
  for(const group of groupNames) {
    const raw=I.groups[group], contract=contracts.groups[group], desc={};
    for(const key of keys) {
      need(typeof raw[key]==="string","Original raw evidence exists");
      const suffix=["primary","official","invocation","compile"].includes(key)?".json":key==="audit_query"?".lean.txt":".log";
      const path="proofs/"+group+"/"+key+suffix;
      desc[key]={path,sha256:H(raw[key]),bytes:bytes(raw[key])};
      if(path in files)need(files[path]===raw[key],"Previously retained evidence stays exact");
      files[path]=raw[key];
      add({[R+"/profile_strengthened_witness/first_compile/actual_dependency_evidence/"+group+"/"+key+suffix]:desc[key].sha256},"actual_evidence:"+group+":"+key);
    }
    const p=JSON.parse(raw.primary), o=JSON.parse(raw.official), v=JSON.parse(raw.invocation), c=JSON.parse(raw.compile);
    reports[group]=p;const row=p.modules[0];
    for(const [key,value] of Object.entries({module_count:1,fresh_kernel_replays:1,fresh_endpoint_audits:contract.endpoints.length,incomplete_modules:0,accepted_dependency_modules:contract.accepted_dependencies,accepted_dependency_compiles:0,accepted_dependency_replays:0,source_recompiles_during_official_gate:0}))
      need(Number.isInteger(p[key])&&p[key]===value,"Actual primary count "+group+":"+key);
    need(p.status==="PASS"&&p.modules.length===1&&p.compiler_sha256===compiler&&p.checker_sha256===checker&&p.helper_sha256===helper,"Genuine original accepted tools/scope");
    need(row.module===contract.module&&row.source_sha256===contract.source_sha256&&same(row.endpoints,contract.endpoints),"Original source/endpoint contract");
    need(/^[0-9a-f]{64}$/.test(row.object_sha256)&&Number.isInteger(row.object_bytes)&&row.object_bytes>=64,"Genuine accepted object");
    if(contract.primary_sha256!==null)need(desc.primary.sha256===contract.primary_sha256,"Prior primary immutable");
    if(contract.object_sha256!==null)need(row.object_sha256===contract.object_sha256&&row.object_bytes===contract.object_bytes,"Prior compiled object immutable");
    if(contract.compile_receipt_sha256!==null)need(desc.compile.sha256===contract.compile_receipt_sha256,"Prior compile immutable");
    contract.primary_sha256=desc.primary.sha256;contract.object_sha256=row.object_sha256;contract.object_bytes=row.object_bytes;contract.compile_receipt_sha256=desc.compile.sha256;
    const closure=clone(p.accepted_module_pins);
    need(Object.keys(closure).length===contract.accepted_dependencies&&!(row.module in closure),"Exact original accepted import scope");
    closure[row.module]={source:row.source_sha256,object:row.object_sha256};
    need(o.status==="PASS"&&v.status==="PASS"&&o.module===row.module&&v.module===row.module,"Actual official receipt status");
    need(same(o.before,closure)&&same(o.after,closure)&&same(v.expected_closure,closure),"Exact same-object source closure");
    need(same(v.protected_before,v.protected_after),"Official protections unchanged");
    need(o.source_recompile===false&&v.source_recompile===false&&v.accepted_import_replays===0&&v.official_replays===1&&v.fresh_endpoint_audits===contract.endpoints.length,"Single original replay scope");
    need(o.address_space_limit_bytes===8589934592&&o.timeout_per_step===1200&&same(o.endpoints,contract.endpoints),"Original official caps");
    need(v.official_receipt_sha256===desc.official.sha256&&row.official_receipt_sha256===desc.official.sha256&&row.invocation_receipt_sha256===desc.invocation.sha256&&v.plan_sha256===p.plan_sha256&&v.wrapper_sha256===p.wrapper_sha256&&v.helper_sha256===helper,"Original official chain");
    need(same(o.steps.map(x=>x.stage),["official_kernel_replay","imported_axiom_audit"])&&o.steps.every(x=>x.returncode===0),"Two completed original official stages");
    need(o.steps[0].log_sha256===H(raw.kernel_log)&&o.steps[1].log_sha256===H(raw.audit_log),"Original official log bytes");
    need(raw.kernel_log.trim()==="replaying "+row.module,"Original kernel target");
    need(raw.audit_query==="import "+row.module+"\n"+contract.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n","Original imported audit query");
    const axioms=audited(raw.audit_log,contract.endpoints);
    need(same(axioms,row.ordered_axiom_audit)&&same(axioms,v.ordered_axiom_audit),"Original ordered allowed-axiom records");
    need(c.status==="COMPILER_SUCCESS"&&c.returncode===0&&c.module===row.module&&c.source_sha256===row.source_sha256&&c.object_sha256===row.object_sha256&&c.object_bytes===row.object_bytes,"Genuine compile/source/object chain");
    need(c.virtual_memory_limit_bytes===8589934592&&Number.isInteger(c.timeout_seconds)&&c.timeout_seconds>=1&&c.timeout_seconds<=1200&&c.compiler_sha256===compiler&&c.compiler_log_sha256===H(raw.compiler_log)&&row.compile_receipt_sha256===desc.compile.sha256,"Strict original compile evidence");
    need(c.official_replay===false&&c.old_import_build===false&&c.protected_inputs_unchanged===true&&same(c.protected_inputs_before,c.protected_inputs_after),"Original compile protections unchanged");
    for(const [name,pair] of Object.entries(closure)) {
      need(same(Object.keys(pair).sort(),["object","source"])&&Object.values(pair).every(x=>/^[0-9a-f]{64}$/.test(x)),"Complete pair");
      need(!(name in pairs)||same(pairs[name],pair),"Shared accepted module conflict: "+name);
      pairs[name]=pair;
    }
    need(p.protected_file_count===Object.keys(p.protected_inputs).length,"Complete primary protections");
    add(p.protected_inputs,group+":primary");add(v.protected_before,group+":official");add(c.protected_inputs_before,group+":compile");
    if(group==="cutoff") {
      need(p.original_interrupted_attempt_classification==="UNKNOWN_NO_TERMINAL_RECEIPT_OBSERVED"&&p.original_interrupted_receipt_relabelled===false&&Object.keys(p.original_interruption_inputs).length===16,"Unchanged original unknown Cutoff history");
      add(p.original_interruption_inputs,"cutoff:original_unknown");
    }
    binding.groups[group]=desc;
    const prior=binding.already_genuine_source_evidence[group==="z"?"ProfileOutputSupport":group==="route"?"ProfileRcRouteProjection":"ReachableCutoffLowerBound"];
    Object.assign(prior,{status:"ACCEPTED_FULL_1_"+contract.endpoints.length,accepted_commit:I.specs[group].commit,accepted_primary_sha256:desc.primary.sha256,compile_receipt_sha256:desc.compile.sha256,object_sha256:row.object_sha256,object_bytes:row.object_bytes,official_receipt_sha256:desc.official.sha256,official_invocation_sha256:desc.invocation.sha256});
  }
  const originalBy=Object.fromEntries(original.modules.map(x=>[x.module,x]));
  need(Object.keys(pairs).length===82&&same(Object.keys(pairs).sort(),Object.keys(originalBy).sort()),"Exactly the original 82-module union");
  const pending=new Set([contracts.groups.z.module,contracts.groups.route.module]);
  for(const row of inventory.modules) {
    const pair=pairs[row.module], old=originalBy[row.module];
    if(pending.has(row.module)) {
      row.status="ACCEPTED_FULL_OFFICIAL_KERNEL_AND_IMPORTED_AUDIT";
      if(row.module===contracts.groups.route.module) {
        row.object_sha256=contracts.groups.route.object_sha256;row.object_bytes=contracts.groups.route.object_bytes;
      }
      const group=row.module===contracts.groups.z.module?"z":"route";
      Object.assign(row,{accepted_result_commit:I.specs[group].commit,accepted_primary_sha256:binding.groups[group].primary.sha256,accepted_official_receipt_sha256:binding.groups[group].official.sha256,accepted_invocation_sha256:binding.groups[group].invocation.sha256});
    }
    for(const [key,value]of Object.entries(old))if(!(pending.has(row.module)&&key==="status")&&!(row.module===contracts.groups.route.module&&["object_sha256","object_bytes"].includes(key)))need(same(row[key],value),"Unchanged original graph field "+row.module+":"+key);
    need(same(pair,{source:row.source_sha256,object:row.object_sha256})&&Number.isInteger(row.object_bytes)&&row.object_bytes>=64,"Exact accepted dependency pair");
    add({[row.source]:row.source_sha256,[row.object]:row.object_sha256},"pair:"+row.module);
  }
  const by=Object.fromEntries(inventory.modules.map(x=>[x.module,x])), reached=new Set(), queue=[...inventory.direct_imports];
  while(queue.length){const name=queue.pop();if(reached.has(name))continue;need(name in by,"Graph edge present");reached.add(name);queue.push(...by[name].direct_p196_imports);}
  need(reached.size===82&&same([...reached].sort(),Object.keys(by).sort())&&!reached.has(inventory.module),"Exact 82 imports, 83 target closure");
  const base=J("history/route_hosted_parent/requirements.json");
  for(const row of base.destinations)add({[row.path]:row.sha256},"original_819");
  need(base.destinations.length===819,"Unchanged original base count");
  for(const [path,pin]of Object.entries(I.prospectiveMap))add({[path]:pin},"retained_locator_union");
  const contents={},destinations=[];
  for(const path of Object.keys(protectedMap).sort()) {
    const hash=protectedMap[path],content=I.locators[hash];
    need(content&&content.sha256===hash&&Number.isInteger(content.bytes)&&content.bytes>=0,"Complete exact locator: "+path);
    contents[hash]=clone(content);destinations.push({path,sha256:hash,bytes:content.bytes,content_key:hash});
  }
  need(!destinations.some(x=>x.path===R+"/anchored_successor_normalization/native/lean/"+inventory.module.replaceAll(".","/")+".olean"),"No supplied new target object");
  binding.status="BOUND_ACTUAL_Z_ROUTE_CUTOFF_ACCEPTANCE";binding.currently_accepted_dependencies=82;binding.pending_dependencies=0;
  contracts.status="FIXED_SOURCE_CONTRACTS_BOUND_ACTUAL_ACCEPTANCE";contracts.currently_accepted_dependencies=82;contracts.pending_dependencies=0;
  inventory.schema="p196-profile-strengthened-witness-accepted-import-inventory-v1";inventory.status="BOUND_ACTUAL_ACCEPTED_DEPENDENCIES";inventory.accepted_dependency_count=82;inventory.pending_dependency_count=0;
  Object.assign(inventory,{accepted_dependency_modules:82,prospective_total_module_closure:83,old_import_compiles:0,old_import_replays:0,actual_dependency_binding_sha256:H(dump(binding))});
  files["dependency_binding.json"]=dump(binding);files["history/actual_binding_0001/acceptance_contracts.unbound.json"]=fixed["acceptance_contracts.json"];files["acceptance_contracts.json"]=dump(contracts);
  files["compile_source/harness/import_inventory.json"]=dump(inventory);
  const inputs=J("compile_source/harness/execution_inputs.unbound.json");
  Object.assign(inputs,{schema:"p196-joint-new-module-execution-inputs-v1",status:"FROZEN_ACCEPTED_IMPORTS_ONLY",import_inventory_sha256:H(dump(inventory)),actual_dependency_binding_sha256:H(dump(binding)),protected_files:destinations.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))});
  files["compile_source/harness/execution_inputs.json"]=dump(inputs);
  const endpoint=J("compile_source/harness/endpoint_plan.unbound.json");
  Object.assign(endpoint,{status:"SOURCE_REVIEWED_ACTUAL_ACCEPTED_DEPENDENCIES_FIRST_COMPILE_PENDING",current_accepted_dependencies:82,pending_dependencies:0,actual_dependency_binding_sha256:H(dump(binding)),import_inventory_sha256:H(dump(inventory))});
  files["compile_source/harness/endpoint_plan.json"]=dump(endpoint);
  const requirements=J("requirements.unbound.json");
  Object.assign(requirements,{schema:"p196-joint-hosted-restoration-requirements-v1",status:"FROZEN_EXACT_ACTUAL_ACCEPTED_INPUTS",accepted_dependencies:82,currently_accepted_dependencies:82,pending_dependencies:0,required_paths:destinations.length,distinct_payloads:Object.keys(contents).length,required_bytes:destinations.reduce((s,x)=>s+x.bytes,0),unique_bytes:Object.values(contents).reduce((s,x)=>s+x.bytes,0),destinations,contents});
  need(same(requirements.artifacts,base.artifacts)&&same(requirements.runtime,base.runtime),"Unchanged three artifacts and runtime");
  files["requirements.json"]=dump(requirements);
  return {files,binding,contracts,inventory,inputs,endpoint,requirements,protectedMap,origins,pairs,reports,checks,compiler_calls:0,checker_calls:0,guard_calls:0,restoration_calls:0,artifact_downloads:0};
}
