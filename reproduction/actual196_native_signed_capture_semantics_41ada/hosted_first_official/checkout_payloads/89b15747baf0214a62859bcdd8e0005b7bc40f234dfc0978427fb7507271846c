"use strict";
/* Pure source/data materialization. No filesystem, process, network, parser, fixture, or proof calls. */
return function materializeBoundData(F, actual, H) {
  const out = {}, events = [];
  const clone = x => JSON.parse(JSON.stringify(x));
  const equal = (a,b) => JSON.stringify(H.canonical(a)) === JSON.stringify(H.canonical(b));
  function need(ok,label) { if(!ok) throw new Error(label); }
  function template(name) { return JSON.parse(F["data/"+name+".template.json"].raw); }
  function putRaw(path, raw, origin) {
    need(typeof raw === "string" && !out[path], "unique exact raw path: "+path);
    const id=H.identity(raw); out[path]={raw,id,origin}; return out[path];
  }
  function put(path,value,origin) { return putRaw(path,H.json(value),origin); }
  function pin(record) { return clone(record.id); }
  function descriptor(path) { const r=out[path]||F[path]; need(r,"evidence exists: "+path); return {path,sha256:r.id.sha256,bytes:r.id.bytes}; }
  const roles=["root_full_acceptance","primary","official_receipt","invocation_receipt","official_report","independent_full_review"];
  for(const role of roles) {
    const r=actual.records[role]; need(r&&equal(H.identity(r.raw),r.id),"exact actual raw: "+role);
    putRaw("reference/lookup_full/"+role+".json",r.raw,{commit:r.commit,role,immutable_original_copy:true});
  }
  const root=JSON.parse(actual.records.root_full_acceptance.raw), primary=JSON.parse(actual.records.primary.raw);
  const gate=template("lookup_full_gate");
  gate.status="BOUND_GENUINE_LOOKUP_FULL_ACCEPTANCE"; gate.full_acceptance_pending=false;
  gate.actual_full_acceptance_commit=actual.records.root_full_acceptance.commit;
  gate.actual_official_source_commit=root.source_commit;
  gate.actual_official_run_id=root.run_id; gate.actual_official_job_id=root.job_id;
  gate.actual_official_run_attempt=root.attempt;
  gate.actual_schemas={};gate.actual_statuses={};
  for(const role of roles.slice(0,5)) {
    const doc=JSON.parse(actual.records[role].raw);
    gate.actual[role]=descriptor("reference/lookup_full/"+role+".json");
    gate.actual_schemas[role]=doc.schema;
    gate.actual_statuses[role]={selector:["status"],value:doc.status};
  }
  gate.actual_root_fields={
    module:["module"],source_sha256:["source_sha256"],object_sha256:["object_sha256"],object_bytes:["object_bytes"],
    compile_receipt_sha256:["original_compile_receipt_sha256"],primary_sha256:["primary","sha256"],
    official_receipt_sha256:["official_receipt_sha256"],invocation_receipt_sha256:["invocation_sha256"],
    official_report_sha256:["official_report_sha256"],full_kernel_acceptance:["full_kernel_acceptance"],
    official_replay_count:["same_object_official_replays"],endpoints:["ordered_endpoints"]
  };
  gate.actual_primary_fields={
    module:["module"],source_sha256:["source_sha256"],object_sha256:["object_sha256"],object_bytes:["object_bytes"],
    checks_pass:["checks_pass"],checks_total:["checks_total"],original_compile_custody_commit:["original_compile_custody_commit"]
  };
  gate.independent_actual_peer={...descriptor("reference/lookup_full/independent_full_review.json"),
    git_blob:actual.records.independent_full_review.id.git_blob,commit:actual.records.independent_full_review.commit,
    status:JSON.parse(actual.records.independent_full_review.raw).status};
  gate.actual_ordered_axioms=clone(root.ordered_axioms);
  gate.actual_primary_remains_pre_peer_record=true;
  gate.actual_primary_checks={pass:primary.checks_pass,total:primary.checks_total};
  gate.actual_strict_custody_commit=primary.original_compile_custody_commit;
  need(Array.isArray(root.ordered_axioms)&&root.ordered_axioms.length===3,"Root ordered axioms are an actual array");
  need(gate.actual_official_run_attempt===1&&Number.isSafeInteger(gate.actual_official_run_id)&&Number.isSafeInteger(gate.actual_official_job_id),
    "actual original provider identifiers");
  put("lookup_full_gate.json",gate,{template:"data/lookup_full_gate.template.json"});
  const imports=template("future_accepted_imports");
  Object.assign(imports,{status:"FROZEN_REQUIRED_SOURCE_OBJECT_IMPORTS_LOOKUP_FULL_GATE_REQUIRED",
    accepted_dependency_modules:90,pending_full_dependency_modules:0,
    lookup_full_acceptance_sha256:actual.records.root_full_acceptance.id.sha256,
    lookup_official_receipt_sha256:actual.records.official_receipt.id.sha256});
  put("accepted_imports.json",imports,{template:"data/future_accepted_imports.template.json"});
  const inventory=template("future_runtime_inventory");
  Object.assign(inventory,{status:"ALL_90_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED",
    accepted_dependency_modules:90,pending_full_dependency_modules:0,
    lookup_full_acceptance:{...pin(actual.records.root_full_acceptance),commit:actual.records.root_full_acceptance.commit}});
  put("compile_source/harness/import_inventory.json",inventory,{template:"data/future_runtime_inventory.template.json"});
  putRaw("compile_source/NativeSignedCaptureSemantics.lean.txt",F["reference/signed_source/NativeSignedCaptureSemantics.lean"].raw,
    {commit:"ee270bd6beb72b5d0f2fea0bba8085a7bb723b9f",unchanged_mathematical_source:true});
  putRaw("compile_source/independent_source_API_review.json",F["reference/root_signed_source_api.json"].raw,
    {commit:"c5aa0638517e341e247e2d47a4a7171a7790b821",unchanged_historical_source_api:true});
  const aliases=JSON.parse(F["data/evidence_alias_template.json"].raw).rows.map(row=>{
    const d=descriptor(row.package_path);
    return {package_path:row.package_path,workspace_relative:row.workspace_relative,sha256:d.sha256,bytes:d.bytes};
  });
  need(aliases.length===19&&new Set(aliases.map(r=>r.workspace_relative)).size===19,"nineteen exact evidence paths");
  const requirements=template("future_requirements"),oldContents=clone(requirements.contents);
  const byPath=Object.fromEntries(aliases.map(r=>["/workspace/scratch/41adaf5a294f/"+r.workspace_relative,r]));
  for(const row of requirements.destinations) {
    if(row.sha256!==null) continue;
    const a=byPath[row.path];need(a,"bound null destination: "+row.path);
    const record=out[a.package_path]||F[a.package_path];need(record,"raw evidence alias");
    Object.assign(row,{sha256:record.id.sha256,bytes:record.id.bytes,content_key:record.id.sha256});
    const content={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:record.id.git_blob,
      sha256:record.id.sha256,bytes:record.id.bytes};
    need(!requirements.contents[row.content_key]||equal(requirements.contents[row.content_key],content),"no conflicting bound content");
    requirements.contents[row.content_key]=content;
    events.push({workspace_path:row.path,package_path:a.package_path,descriptor:pin(record)});
  }
  for(const [key,value] of Object.entries(oldContents)) need(equal(value,requirements.contents[key]),"unchanged inherited locator: "+key);
  Object.assign(requirements,{status:"BOUND_EXACT_ACCEPTED_IMPORTS",accepted_dependencies:90,
    pending_full_dependencies:0,lookup_full_acceptance_pending:false,
    lookup_full_acceptance_sha256:actual.records.root_full_acceptance.id.sha256,
    distinct_payloads:Object.keys(requirements.contents).length,
    required_bytes:requirements.destinations.reduce((s,r)=>s+r.bytes,0),
    unique_bytes:Object.values(requirements.contents).reduce((s,r)=>s+r.bytes,0)});
  need(requirements.destinations.length===201&&new Set(requirements.destinations.map(r=>r.path)).size===201,"exact 201 destinations");
  need(equal(Object.keys(requirements.contents).sort(),Array.from(new Set(requirements.destinations.map(r=>r.content_key))).sort()),"no undeclared unused content");
  need(requirements.destinations.every(r=>Number.isSafeInteger(r.bytes)&&r.bytes>0&&r.content_key===r.sha256),"all destinations bound");
  put("requirements.json",requirements,{template:"data/future_requirements.template.json",retained_content_locators:Object.keys(oldContents).length});
  const unique=new Map();
  for(const content of Object.values(requirements.contents)) {
    const c=content.kind==="git_blob"?content:content.carrier;
    if(!c)continue;
    need(c.kind==="git_blob"&&c.repository==="taco-jpg/p196-algorithm","same repository checkout payload");
    const d={sha256:c.sha256,git_blob:c.blob,bytes:c.bytes};
    need(!unique.has(d.sha256)||equal(unique.get(d.sha256),d),"consistent repeated checkout payload");
    unique.set(d.sha256,d);
  }
  const entries=Array.from(unique.values()).sort((a,b)=>(a.sha256 < b.sha256 ? -1 : a.sha256 > b.sha256 ? 1 : 0));
  function treeId(rows) {
    const parts=rows.map(r=>{
      need(/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob),"canonical checkout entry");
      const head=H.utf8("100644 "+r.sha256+"\0"),b=new Uint8Array(head.length+20);b.set(head);
      for(let i=0;i<20;i++)b[head.length+i]=parseInt(r.git_blob.slice(2*i,2*i+2),16);return b;
    });
    const length=parts.reduce((s,b)=>s+b.length,0),header=H.utf8("tree "+length+"\0"),all=new Uint8Array(header.length+length);
    all.set(header);let at=header.length;for(const b of parts){all.set(b,at);at+=b.length;}return H.digest1(all);
  }
  const index=template("future_checkout_payload_index");
  Object.assign(index,{lookup_full_pending:false,entries,entry_count:entries.length,git_tree:treeId(entries),
    origin_requirements:pin(out["requirements.json"]),
    maximum_payload_bytes:Math.max(...entries.map(r=>r.bytes)),total_payload_bytes:entries.reduce((s,r)=>s+r.bytes,0)});
  need(index.maximum_payload_bytes<=4*1024*1024,"bounded checkout payloads");
  put("checkout_payload_index.json",index,{template:"data/future_checkout_payload_index.template.json",git_tree_identity_computed_from_exact_entries:true});
  const transport=template("future_checkout_transport_contract");
  Object.assign(transport,{status:"BOUND_EXACT_ACCEPTED_IMPORTS_CHECKOUT_TRANSPORT_SOURCE_ONLY",
    accepted_dependency_modules:90,pending_full_dependencies:0,
    lookup_full_acceptance:{...pin(actual.records.root_full_acceptance),commit:actual.records.root_full_acceptance.commit},
    original_requirements:pin(out["requirements.json"]),
    scope:"NativeSignedCaptureSemantics first strict compile; all 90 imported modules are FULL accepted",
    next_gate:"Independent final operations and matching decoder review, then Root alone may authorize one new target compile."});
  Object.assign(transport.checkout,{direct_git_payloads:Object.values(requirements.contents).filter(c=>c.kind==="git_blob").length,
    git_tree:index.git_tree,index:{path:"checkout_payload_index.json",...pin(out["checkout_payload_index.json"])},
    max_file_bytes:index.maximum_payload_bytes,total_bytes:index.total_payload_bytes,unique_payloads:index.entry_count});
  transport.current_records.distinct_payload_locators=requirements.distinct_payloads;
  put("checkout_transport_contract.json",transport,{template:"data/future_checkout_transport_contract.template.json"});
  const contracts=template("future_acceptance_contracts");
  Object.assign(contracts,{status:"BOUND_EXACT_NUMERIC_AND_LOOKUP_FULL_EVIDENCE",evidence_aliases:aliases,
    lookup_full:descriptor("reference/lookup_full/root_full_acceptance.json")});
  put("acceptance_contracts.json",contracts,{template:"data/future_acceptance_contracts.template.json"});
  const binding=template("future_dependency_binding");
  Object.assign(binding,{status:"FROZEN_EXACT_NUMERIC_AND_LOOKUP_FULL_IMPORTS",accepted_dependencies:90,
    pending_full_dependencies:0,distinct_payloads:requirements.distinct_payloads,
    lookup_full_acceptance_commit:actual.records.root_full_acceptance.commit,lookup_full_acceptance_pending:false,
    lookup_full_gate_sha256:out["lookup_full_gate.json"].id.sha256,
    runtime_inventory_sha256:out["compile_source/harness/import_inventory.json"].id.sha256,
    accepted_import_receipt_sha256:out["accepted_imports.json"].id.sha256});
  put("dependency_binding.json",binding,{template:"data/future_dependency_binding.template.json"});
  const inputs=template("future_execution_inputs");
  Object.assign(inputs,{status:"FROZEN_REQUIRED_IMPORT_BYTES_LOOKUP_FULL_GATE_REQUIRED",
    accepted_dependency_modules:90,pending_full_dependency_modules:0,lookup_full_acceptance_pending:false,
    lookup_full_acceptance_sha256:actual.records.root_full_acceptance.id.sha256,
    import_inventory_sha256:out["compile_source/harness/import_inventory.json"].id.sha256,
    requirements_sha256:out["requirements.json"].id.sha256,
    protected_files:requirements.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})).sort((a,b)=>(a.path < b.path ? -1 : a.path > b.path ? 1 : 0))});
  put("compile_source/harness/execution_inputs.json",inputs,{template:"data/future_execution_inputs.template.json"});
  const endpoint=template("future_endpoint_plan");
  Object.assign(endpoint,{pending_full_dependency_modules:0,lookup_full_acceptance_pending:false,
    full_acceptance_sha256:actual.records.root_full_acceptance.id.sha256});
  put("compile_source/harness/endpoint_plan.json",endpoint,{template:"data/future_endpoint_plan.template.json"});
  return {files:out,aliases,checkout_entries:entries,checkout_tree:index.git_tree,binding_events:events,
    counts:{imports:90,closure:91,protected_paths:201,compile_protections:202,
      distinct_payloads:requirements.distinct_payloads,checkout_payloads:index.entry_count,checkout_bytes:index.total_payload_bytes,
      checkout_max_bytes:index.maximum_payload_bytes,required_bytes:requirements.required_bytes,unique_bytes:requirements.unique_bytes,
      retained_content_locators:Object.keys(oldContents).length,new_content_locators:requirements.distinct_payloads-Object.keys(oldContents).length},
    subject_calls:0,compiler_calls:0,proof_calls:0,original_calls:0,ref_calls:0};
};
