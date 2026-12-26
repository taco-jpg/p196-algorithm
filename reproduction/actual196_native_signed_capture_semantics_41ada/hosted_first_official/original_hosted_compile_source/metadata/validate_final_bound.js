"use strict";
/* New final source/data comparator only. It does not import, evaluate, or invoke any Python, Lean, decoder, fixture, runtime, or proof subject. */
return function validateFinalBound(I,H) {
  const checks=[];
  function c(ok,label,detail=null){checks.push({label,pass:!!ok,...(detail===null?{}:{detail})});}
  const eq=(a,b)=>JSON.stringify(H.canonical(a))===JSON.stringify(H.canonical(b));
  const sort=a=>a.slice().sort((x,y)=>x<y?-1:x>y?1:0);
  const F=I.files,P=I.prepared,T=I.templates;
  function doc(path){return JSON.parse(F[path].raw);}
  function prep(path){return JSON.parse(P[path].raw);}
  function descriptor(path){return {path,sha256:F[path].id.sha256,bytes:F[path].id.bytes};}
  function select(value,path){for(const k of path){if(!value||typeof value!=="object"||Array.isArray(value)||!Object.hasOwn(value,k))return {missing:true};value=value[k];}return value;}
  const plan=doc("plan.json"),gate=doc("lookup_full_gate.json"),requirements=doc("requirements.json"),
    inventory=doc("compile_source/harness/import_inventory.json"),inputs=doc("compile_source/harness/execution_inputs.json"),
    imports=doc("accepted_imports.json"),binding=doc("dependency_binding.json"),contracts=doc("acceptance_contracts.json"),
    index=doc("checkout_payload_index.json"),transport=doc("checkout_transport_contract.json"),
    cc=doc("compile_source/first_compile_contract.json"),eps=doc("compile_source/harness/endpoint_plan.json");
  const roles=["root_full_acceptance","primary","official_receipt","invocation_receipt","official_report","independent_full_review"];
  const A=Object.fromEntries(roles.map(k=>[k,doc("reference/lookup_full/"+k+".json")]));
  const R=A.root_full_acceptance,S=gate.known_strict,lookup=S.module;
  for(const [name,r] of Object.entries(F))c(eq(H.identity(r.raw),r.id),"final raw identity "+name);
  c(R.schema==="p196-root-native-lookup-clause-capture-full-acceptance-v1","genuine Root FULL schema");
  c(R.status==="ACCEPTED_FULL_ORIGINAL_STRICT_COMPILE_SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT","genuine Root FULL status");
  c(R.full_kernel_acceptance===true&&R.same_object_official_replays===1&&R.fresh_endpoint_audits===3,"genuine FULL one module / three endpoints");
  c(R.source_commit===gate.actual_official_source_commit&&R.run_id===gate.actual_official_run_id&&R.job_id===gate.actual_official_job_id&&
    R.attempt===gate.actual_official_run_attempt&&R.attempt===1,"exact observed official identity");
  c(gate.actual_full_acceptance_commit==="ec0511fe4f4903340a25ec66d73d9557d4c31655","immutable Root FULL commit");
  c(Array.isArray(R.ordered_axioms)&&eq(R.ordered_axioms,[["propext","Quot.sound"],["propext","Quot.sound"],["propext","Classical.choice","Quot.sound"]]),
    "Root ordered axioms use the actual array schema");
  for(const k of roles.slice(0,5)){
    const path="reference/lookup_full/"+k+".json";
    c(eq(gate.actual[k],descriptor(path)),"gate exact raw descriptor "+k);
    c(A[k].schema===gate.actual_schemas[k]&&select(A[k],gate.actual_statuses[k].selector)===gate.actual_statuses[k].value,
      "genuine role schema/status "+k);
  }
  const rootExpected={module:lookup,source_sha256:S.source_sha256,object_sha256:S.object_sha256,object_bytes:S.object_bytes,
    compile_receipt_sha256:S.compile_receipt_sha256,primary_sha256:gate.actual.primary.sha256,
    official_receipt_sha256:gate.actual.official_receipt.sha256,invocation_receipt_sha256:gate.actual.invocation_receipt.sha256,
    official_report_sha256:gate.actual.official_report.sha256,full_kernel_acceptance:true,official_replay_count:1,
    endpoints:gate.required_full_scope.endpoints};
  c(eq(sort(Object.keys(rootExpected)),sort(Object.keys(gate.actual_root_fields))),"all twelve actual Root selectors");
  for(const[k,v]of Object.entries(rootExpected))c(eq(select(R,gate.actual_root_fields[k]),v),"actual Root selector "+k);
  const primaryExpected={module:lookup,source_sha256:S.source_sha256,object_sha256:S.object_sha256,object_bytes:S.object_bytes,
    checks_pass:52,checks_total:52,original_compile_custody_commit:"aa52b46c542bffa93d247101018f1f874792d7f1"};
  c(eq(sort(Object.keys(primaryExpected)),sort(Object.keys(gate.actual_primary_fields))),"all seven actual primary selectors");
  for(const[k,v]of Object.entries(primaryExpected))c(eq(select(A.primary,gate.actual_primary_fields[k]),v),"actual primary selector "+k);
  c(!Object.hasOwn(A.primary,"all_checks_pass")&&!Object.hasOwn(A.primary,"compile_receipt_sha256"),
    "absent historical primary fields are not synthesized");
  c(A.primary.independent_full_pending===true&&A.primary.root_full_adoption===false,"historical primary pre-peer status retained");
  c(A.official_report.original_compile_receipt_sha256===S.compile_receipt_sha256,"actual report binds genuine strict receipt");
  c(A.independent_full_review.status==="PASS_NATIVE_LOOKUP_CLAUSE_CAPTURE_FIRST_OFFICIAL_FULL"&&
    A.independent_full_review.full_kernel_acceptance===true,"genuine independent actual FULL peer");
  c(gate.independent_actual_peer.sha256===F["reference/lookup_full/independent_full_review.json"].id.sha256&&
    gate.independent_actual_peer.git_blob===F["reference/lookup_full/independent_full_review.json"].id.git_blob,
    "independent peer exact raw binding");
  const strict=JSON.parse(P["reference/lookup_strict/root_strict_adoption.json"].raw),
    sr=JSON.parse(P["reference/lookup_strict/compile_receipt.json"].raw),
    report=JSON.parse(P["reference/lookup_strict/compiled_only_report.json"].raw);
  c(strict.status==="ACCEPTED_STRICT_COMPILE_ONLY_OFFICIAL_PENDING"&&strict.full_kernel_acceptance===false,
    "strict predecessor remains historical strict-only");
  for(const key of ["module","source_sha256","source_bytes","object_sha256","object_bytes","compile_receipt_sha256"])
    c(strict[key]===S[key],"unchanged strict identity "+key);
  c(P["reference/lookup_strict/compile_receipt.json"].id.sha256===S.compile_receipt_sha256&&
    sr.source_sha256===S.source_sha256&&sr.object_sha256===S.object_sha256&&sr.object_bytes===S.object_bytes,
    "one same original Lookup source/object/receipt");
  c(eq(report.complete_closure,A.official_report.complete_closure),"strict and official Lookup complete closure identical");
  const sourceInventory=prep("reference/signed_source/import_inventory.json"),
    known=prep("data/known_required_pairs.json"),li=prep("reference/signed_source/reference/lookup/import_inventory.json"),
    numeric=prep("reference/numeric/actual_full_primary.json"),nfull=prep("reference/numeric/root_full_acceptance.json"),
    api=prep("reference/root_signed_source_api.json");
  c(sourceInventory.accepted_import_module_count===89&&sourceInventory.pending_import_module_count===1&&
    sourceInventory.all_import_module_count===90&&sourceInventory.target_closure_module_count===91,
    "historical Signed source inventory retains exact 89 plus one");
  c(api.accepted_import_module_count===89&&api.pending_import_module_count===1&&api.all_import_module_count===90&&
    api.complete_target_closure===91,"historical Root source/API counts unchanged");
  c(F["compile_source/NativeSignedCaptureSemantics.lean.txt"].raw===P["reference/signed_source/NativeSignedCaptureSemantics.lean"].raw,
    "all target Lean source bytes unchanged");
  c(F["compile_source/NativeSignedCaptureSemantics.lean.txt"].id.sha256===plan.source_sha256&&plan.source_bytes===13047&&
    F["compile_source/NativeSignedCaptureSemantics.lean.txt"].id.bytes===13047,"exact 13047-byte target source");
  c(F["compile_source/independent_source_API_review.json"].raw===P["reference/root_signed_source_api.json"].raw,
    "all Root source/API bytes unchanged");
  c(nfull.status==="PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_ORIGINAL_FULL_ACCEPTANCE"&&nfull.all_checks_pass===true&&
    numeric.incomplete_modules.length===0&&eq(nfull.module,numeric.modules[0]),"accepted Numeric actual schema and module");
  const numericPair=numeric.modules[0],np={...numeric.accepted_module_pins,
    [numericPair.module]:{source:numericPair.source_sha256,object:numericPair.object_sha256}};
  const lp=Object.fromEntries(li.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  c(Object.keys(np).length===86&&Object.keys(lp).length===31,"exact Numeric and Lookup parent counts");
  c(Object.keys(lp).filter(n=>Object.hasOwn(np,n)).length===28,"exact 28 shared accepted pairs");
  const union={...np};
  for(const[n,pair]of Object.entries(lp)){c(!union[n]||eq(union[n],pair),"shared pair consistency "+n);union[n]=pair;}
  c(Object.keys(union).length===89,"original accepted union has 89 pairs");
  const historic=Object.fromEntries(sourceInventory.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  c(eq(union,historic),"all historical 89 pairs retained");
  union[lookup]={source:S.source_sha256,object:S.object_sha256};
  c(Object.keys(union).length===90&&eq(binding.accepted_module_pins,union),"exact 90 FULL imports");
  const byName=Object.fromEntries(inventory.modules.map(r=>[r.module,r])),byKnown=Object.fromEntries(known.modules.map(r=>[r.module,r]));
  c(inventory.modules.length===90&&Object.keys(byName).length===90&&eq(sort(Object.keys(byName)),sort(Object.keys(union))),
    "ninety unique complete inventory rows");
  const expected={},ROOT="/workspace/scratch/41adaf5a294f/",BASE="anchored_successor_normalization/native/lean/";
  for(const row of inventory.modules){
    const n=row.module,k=byKnown[n];
    for(const kind of ["source","object"]){
      const path=BASE+n.replaceAll(".","/")+(kind==="source"?".lean":".olean");
      c(row[kind]===path,"canonical import path "+n+" "+kind);
      c(row[kind+"_sha256"]===k[kind+"_sha256"]&&row[kind+"_sha256"]===union[n][kind],"unchanged import digest "+n+" "+kind);
      c(row[kind+"_bytes"]===k[kind+"_bytes"]&&Number.isSafeInteger(row[kind+"_bytes"])&&row[kind+"_bytes"]>0,
        "unchanged import size "+n+" "+kind);
      expected[ROOT+path]={sha256:row[kind+"_sha256"],bytes:row[kind+"_bytes"]};
    }
    c(eq(row.direct_p196_imports,k.direct_p196_imports)&&row.direct_p196_imports.every(n=>Object.hasOwn(byName,n)),
      "unchanged accepted import graph "+n);
  }
  const imported=F["compile_source/NativeSignedCaptureSemantics.lean.txt"].raw.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
  c(eq(imported,inventory.direct_p196_imports)&&eq(imported,[lookup,numericPair.module]),"exact target direct imports");
  const seen=new Set(),todo=[...imported];while(todo.length){const n=todo.pop();if(seen.has(n))continue;seen.add(n);if(byName[n])todo.push(...byName[n].direct_p196_imports);}
  c(eq(sort([...seen]),sort(Object.keys(byName)))&&!seen.has(plan.module),"actual transitive graph is exactly 90 imports");
  const descriptors=()=>sort(Object.keys(expected)).map(path=>({path,...expected[path]}));
  c(eq(imports.protected_files,descriptors())&&imports.protected_files.length===180,"exact 180 imported-pair protection rows");
  expected[ROOT+"anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean"]={sha256:plan.runtime.compiler_sha256,bytes:8880};
  expected[ROOT+"anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker"]={sha256:plan.runtime.checker_sha256,bytes:154840392};
  c(contracts.evidence_aliases.length===19,"exact nineteen evidence aliases");
  for(const row of contracts.evidence_aliases){
    const file=F[row.package_path];
    c(!!file&&file.id.sha256===row.sha256&&file.id.bytes===row.bytes,"exact evidence alias "+row.package_path);
    c(eq(sort(Object.keys(row)),["bytes","package_path","sha256","workspace_relative"]),"strict alias field shape "+row.package_path);
    c(row.workspace_relative.startsWith("native_signed_capture_semantics/first_compile/")&&!Object.hasOwn(expected,ROOT+row.workspace_relative),
      "unique owned evidence destination "+row.workspace_relative);
    expected[ROOT+row.workspace_relative]={sha256:row.sha256,bytes:row.bytes};
  }
  c(Object.keys(expected).length===201&&plan.protected_paths===201&&plan.prospective_compile_protection_entries===202,
    "exact 201 prior inputs and 202 target compile protections");
  c(eq(inputs.protected_files,descriptors()),"complete ordered input map");
  const dest=Object.fromEntries(requirements.destinations.map(r=>[r.path,r]));
  c(requirements.destinations.length===201&&Object.keys(dest).length===201,"exact unique restoration destinations");
  for(const[path,pin]of Object.entries(expected)){
    const r=dest[path];c(!!r&&r.sha256===pin.sha256&&r.bytes===pin.bytes&&r.content_key===pin.sha256,"exact restoration descriptor "+path);
  }
  const oldReq=prep("data/future_requirements.template.json");
  for(const[sha,loc]of Object.entries(oldReq.contents))c(eq(loc,requirements.contents[sha]),"unchanged original content locator "+sha);
  c(Object.keys(oldReq.contents).length===192&&Object.keys(requirements.contents).length===200,"192 inherited and eight new locators");
  c(eq(sort(Object.keys(requirements.contents)),sort([...new Set(requirements.destinations.map(r=>r.content_key))])),
    "no extra unused restored payloads");
  c(requirements.required_bytes===requirements.destinations.reduce((s,r)=>s+r.bytes,0)&&
    requirements.unique_bytes===Object.values(requirements.contents).reduce((s,r)=>s+r.bytes,0),"exact restored byte totals");
  const expectedCheckout={};
  for(const[sha,row]of Object.entries(requirements.contents)){
    c(row.sha256===sha&&Number.isSafeInteger(row.bytes)&&row.bytes>0,"exact content identity "+sha);
    const candidate=row.kind==="git_blob"?row:row.carrier;
    if(candidate){
      const item={sha256:candidate.sha256,git_blob:candidate.blob,bytes:candidate.bytes};
      c(candidate.kind==="git_blob"&&candidate.repository==="taco-jpg/p196-algorithm","same-repository checkout carrier "+sha);
      c(!expectedCheckout[item.sha256]||eq(expectedCheckout[item.sha256],item),"consistent checkout carrier "+sha);
      expectedCheckout[item.sha256]=item;
    }
  }
  c(index.entries.length===136&&Object.keys(expectedCheckout).length===136&&eq(index.entries,
    sort(Object.keys(expectedCheckout)).map(k=>expectedCheckout[k])),"exact 136 checkout entries");
  c(index.total_payload_bytes===16750939&&index.total_payload_bytes===index.entries.reduce((s,r)=>s+r.bytes,0)&&
    index.maximum_payload_bytes===3154488&&index.maximum_payload_bytes===Math.max(...index.entries.map(r=>r.bytes)),
    "exact checkout sum and maximum");
  c(index.git_tree==="6e6aa214713d6c4018273fcae330b89fd48fff30"&&index.git_tree===plan.checkout_payload_tree&&
    index.git_tree===transport.checkout.git_tree,"published checkout tree matches all consumers");
  c(eq(index.origin_requirements,F["requirements.json"].id)&&eq(transport.original_requirements,F["requirements.json"].id),
    "exact final requirements pin in both checkout contracts");
  c(transport.checkout.unique_payloads===136&&transport.checkout.direct_git_payloads===135&&
    transport.checkout.additional_distinct_nested_carriers===1&&transport.checkout.nested_carrier_uses===1,
    "135 direct checkout payloads and one nested gzip carrier");
  c(transport.current_records.destinations===201&&transport.current_records.distinct_payload_locators===200,
    "transport counts match final restored input scope");
  const rt=prep("data/runtime_descriptors.json");
  c(eq(requirements.runtime,rt.runtime)&&eq(requirements.artifacts,rt.artifacts)&&requirements.artifacts.length===3,
    "all three accepted runtime/common/factoring descriptors unchanged");
  const currentData=[
    [plan,"accepted_dependencies","pending_full_dependencies"],[requirements,"accepted_dependencies","pending_full_dependencies"],
    [binding,"accepted_dependencies","pending_full_dependencies"],[inventory,"accepted_dependency_modules","pending_full_dependency_modules"],
    [imports,"accepted_dependency_modules","pending_full_dependency_modules"],[inputs,"accepted_dependency_modules","pending_full_dependency_modules"],
    [cc,"accepted_dependencies","pending_full_dependencies"],[transport,"accepted_dependency_modules","pending_full_dependencies"]];
  for(let i=0;i<currentData.length;i++){const[v,a,b]=currentData[i];c(v[a]===90&&v[b]===0,"current acceptance counters "+i);}
  c(plan.lookup_full_acceptance_pending===false&&gate.full_acceptance_pending===false&&cc.lookup_full_acceptance_pending===false&&
    inventory.lookup_full_acceptance.sha256===F["reference/lookup_full/root_full_acceptance.json"].id.sha256,
    "genuine FULL execution prerequisite resolved without target acceptance");
  const planPins={
    restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",
    harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",
    workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",
    dependency_binding_sha256:"dependency_binding.json",compile_contract_sha256:"compile_source/first_compile_contract.json",
    acceptance_contracts_sha256:"acceptance_contracts.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",
    endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",
    accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",
    checkout_transport_contract_sha256:"checkout_transport_contract.json",lookup_full_gate_sha256:"lookup_full_gate.json"};
  for(const[key,path]of Object.entries(planPins))c(plan[key]===F[path].id.sha256,"plan named digest "+key);
  for(const[key,path]of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",
    execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",
    endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",
    accepted_import_receipt_sha256:"accepted_imports.json",lookup_full_gate_sha256:"lookup_full_gate.json"}))
    c(cc[key]===F[path].id.sha256,"compile contract named digest "+key);
  c(plan.compile_source_files.length===7&&new Set(plan.compile_source_files.map(r=>r.path)).size===7,"seven unique compile-source files");
  for(const r of plan.compile_source_files){const f=F["compile_source/"+r.path];c(f&&f.id.sha256===r.sha256&&f.id.bytes===r.bytes,
    "compile-source raw descriptor "+r.path);}
  c(cc.protected_paths===201&&cc.prospective_compile_protection_entries===202&&cc.source_bytes===13047,"compile contract exact input/source counts");
  c(cc.compiler_timeout_seconds===plan.first_timeout_seconds&&plan.first_timeout_seconds===60&&
    cc.address_space_limit_bytes===plan.address_space_limit_bytes&&plan.address_space_limit_bytes===8589934592&&
    cc.lean_threads===1&&plan.lean_threads===1&&cc.stack_kib===262144&&plan.stack_kib===262144&&cc.warning_as_error===true,
    "unchanged 60-second / 8GiB / one-thread / stack262144 strict limits");
  c(plan.module===inventory.module&&plan.module===cc.module&&plan.module===eps.module&&plan.module_count===1&&plan.endpoint_count===3&&
    eq(plan.endpoints,eps.endpoints)&&eq(plan.endpoints,cc.endpoints)&&eq(plan.endpoints,api.ordered_endpoints),
    "one exact new module and three unchanged ordered endpoint statements");
  const derive=[];
  for(const d of I.derivations){
    const original=T[d.name].raw,final=F[d.name].raw;
    c(eq(H.identity(original),d.source_template),"effective frozen template "+d.name);
    let built="",cursor=0;const positions=[];const re=/__P196_[A-Z0-9_]+__/g;let m;
    const values=Object.fromEntries(d.substitutions.map(r=>[r.token,String(r.value)]));
    while((m=re.exec(original))!==null){
      built+=original.slice(cursor,m.index);const val=values[m[0]];
      c(typeof val==="string","declared actual source slot "+d.name+" "+m[0]);
      positions.push({start:built.length,old:m[0],value:val});built+=val;cursor=m.index+m[0].length;
    }
    built+=original.slice(cursor);
    c(built===final,"exact forward source binding "+d.name);
    let inverse=final;for(const x of positions.slice().reverse()){
      c(inverse.slice(x.start,x.start+x.value.length)===x.value,"exact inverse slot range "+d.name+" "+x.old);
      inverse=inverse.slice(0,x.start)+x.old+inverse.slice(x.start+x.value.length);
    }
    c(inverse===original,"exact inverse source binding "+d.name);
    for(const s of d.substitutions)c(positions.filter(x=>x.old===s.token).length===s.count,"exact substitution count "+d.name+" "+s.token);
    c(!/__P196_[A-Z0-9_]+__/.test(final),"no unbound source marker "+d.name);
    derive.push({name:d.name,operations:d.substitutions.length,substitutions:positions.length});
  }
  c(I.derivations.length===7,"all seven source templates bound exactly once");
  c(F["print_retained_diagnostics.py"].raw===T["print_retained_diagnostics.py"].raw&&
    F["workflow.yml.draft"].raw===T["workflow.yml.draft"].raw,"producer and workflow bytes unchanged");
  c(F["reference/owned_decoder/decode_owned_original.js"].id.sha256==="601925f760988aa07d77f58ff91ea79c15c2377f8296e834d1563763c6e59136"&&
    F["reference/owned_decoder/decode_owned_original.js"].id.bytes===12006,"accepted decoder source unchanged and unevaluated");
  const dc=I.decoder_contract;
  c(dc.producer_sha256===F["print_retained_diagnostics.py"].id.sha256&&dc.fixed_role_count===23&&
    dc.maximum_file_bytes===4194304&&dc.maximum_total_bytes===16777216&&dc.chunk_bytes===3072&&
    dc.maximum_original_log_utf8_bytes===67108864,"exact original diagnostic byte contract");
  const cr=F["run_first_compile.py"].raw;
  const start=cr.indexOf("    bindings = {"),end=cr.indexOf("\n    for key, value in bindings.items()",start);
  c(start>=0&&end>start,"bounded literal dispatch binding block");
  const dispatchKeys=[...cr.slice(start,end).matchAll(/'([a-z_0-9]+)'\s*:/g)].map(x=>x[1]);
  c(dispatchKeys.length===20&&new Set(dispatchKeys).size===20&&eq(sort(dispatchKeys),
    sort(["plan_sha256","coordinator_sha256","source_manifest_sha256",...Object.keys(planPins)])),"all twenty actual dispatch digest selectors");
  c(cr.includes("plan['protected_paths'] == PROTECTED_COUNT")&&cr.includes("PROTECTED_COUNT = int('201')"),"coordinator exact protected-count literal");
  c(F["restore_inputs.py"].raw.includes("int('201')")||F["restore_inputs.py"].raw.includes("== 201"),"restorer exact 201-count guard");
  c(F["install_new_source.py"].raw.includes("contract['protected_paths']==201"),"installer exact 201-count guard");
  c(cr.indexOf("lookup_full = require_lookup_full(package, plan)")<cr.indexOf("workspace, parent_inventory, provenance = context(package, plan, evidence)"),
    "genuine FULL gate precedes provider and restoration");
  c(cr.includes("git/commits/")&&cr.includes("actions/runs?head_sha=")&&cr.includes("Exact reviewed single-parent dispatch"),
    "provider identity and one-original-run gates retained");
  c(plan.actual_object===null&&plan.actual_compile_receipt===null&&plan.first_compile_source_commit===null&&
    plan.first_compile_run_id===null&&plan.first_compile_job_id===null,"all future target original result fields remain null");
  c(plan.full_kernel_acceptance===false&&plan.official_replays===0&&plan.old_import_compiles===0&&plan.old_proof_replays===0&&
    plan.native_adapter_executed===false&&plan.native_queries===0&&plan.execution_authorized===false,
    "new-source strict-only scope; no accepted-source or native proof call");
  return {schema:"p196-native-signed-capture-semantics-final-source-data-validation-v1",
    status:checks.every(x=>x.pass)?"PASS_FINAL_ACTUAL_BOUND_SOURCE_METADATA":"SOURCE_METADATA_FINDING",
    all_checks_pass:checks.every(x=>x.pass),checks_total:checks.length,checks_pass:checks.filter(x=>x.pass).length,
    checks,source_bindings:derive,accepted_imports:90,target_closure:91,restoration_paths:201,
    distinct_payloads:200,checkout_payloads:136,compile_protections:202,
    actual_schema_selectors:12+7+5,old_accepted_validator_replays:0,
    python_calls:0,lean_calls:0,subject_calls:0,fixture_calls:0,decoder_calls:0,
    compiler_calls:0,proof_calls:0,original_calls:0,activation_calls:0,ref_calls:0};
};
