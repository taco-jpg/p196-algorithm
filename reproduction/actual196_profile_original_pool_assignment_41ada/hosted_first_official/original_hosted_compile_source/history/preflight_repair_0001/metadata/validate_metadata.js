function validateOriginalPoolMetadata(F, C, H) {
  const checks = [];
  const canonical = v => JSON.stringify(v && typeof v === "object"
    ? (Array.isArray(v) ? v.map(x => JSON.parse(canonical(x))) :
       Object.fromEntries(Object.keys(v).sort().map(k => [k, JSON.parse(canonical(v[k]))]))) : v);
  const test = (id, value) => checks.push({id, pass:value === true});
  const eq = (id,a,b) => test(id,canonical(a) === canonical(b));
  const j = p => JSON.parse(F[p]);
  const p=j("plan.json"), q=j("requirements.json"), i=j("compile_source/harness/import_inventory.json"),
        input=j("compile_source/harness/execution_inputs.json"), contract=j("compile_source/first_compile_contract.json"),
        b=j("dependency_binding.json"), c=j("acceptance_contracts.json"),
        base=j("reference/accepted_parent_requirements.json"), oldi=j("reference/accepted_parent_inventory.json"),
        hi=j("history/accepted_target_source/import_inventory.json"), sourceReview=j("compile_source/independent_source_API_review.json");
  const records=Object.fromEntries(Object.entries(b.existing_pool).map(([role,r])=>[role,F[r.path]]));
  const primary=JSON.parse(records.primary), full=JSON.parse(records.full_acceptance), peer=JSON.parse(records.peer_review),
        official=JSON.parse(records.official), invocation=JSON.parse(records.invocation), compiled=JSON.parse(records.compile);
  const native=c.native_cnf, nv=j(native.verification.path), ns=j(native.canonical_summary.path),
        ni=j(native.source_inventory.path), nc=j(native.custody_inventory.path);
  eq("target source",H(F["compile_source/"+C.group+".lean.txt"]),{sha256:C.source_sha256,bytes:7758});
  eq("source API",H(F["compile_source/independent_source_API_review.json"]).sha256,C.source_review_sha256);
  eq("unchanged endpoint plan",H(F["compile_source/harness/endpoint_plan.json"]).sha256,c.target.endpoint_plan_sha256);
  eq("source direct imports",F["compile_source/"+C.group+".lean.txt"].split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.split("--")[0].trim().split(/\s+/).slice(1).filter(x=>x.startsWith("P196."))),i.direct_p196_imports);
  eq("exact new direct import inventory",i.direct_p196_imports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge","P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"]);
  eq("review source",sourceReview.source_sha256,C.source_sha256);eq("review bytes",sourceReview.source_bytes,7758);
  eq("review endpoints",sourceReview.qualified_endpoints,C.qualified_endpoints);
  eq("plan endpoints",p.endpoints,C.qualified_endpoints);eq("plan endpoint count",p.endpoint_count,2);
  eq("review source boundary",sourceReview.reviewed_commit,C.source_commit);
  eq("historical source inventory",H(F["history/accepted_target_source/import_inventory.json"]).sha256,sourceReview.import_inventory_sha256);
  for(const key of ["actual_object","actual_compile_receipt","actual_official_acceptance"])eq("historical actual slot "+key,sourceReview[key],null);
  eq("historical source review not activation",sourceReview.execution_authorized,false);
  eq("actual source status",i.status,"ALL_ACTUAL_ACCEPTED_IMPORTS_NO_TARGET_OBJECT");
  eq("actual contracts status",c.status,"ALL_89_DEPENDENCIES_ACTUALLY_ACCEPTED_TARGET_UNCOMPILED");
  eq("actual dependency binding status",b.status,"BOUND_ACTUAL_EXISTING_POOL_FULL_AND_NATIVE_CNF_NO_EXECUTION");
  const current=Object.fromEntries(i.modules.map(r=>[r.module,r])), old=Object.fromEntries(oldi.modules.map(r=>[r.module,r]));
  eq("89 unique imports",Object.keys(current).length,89);eq("89 rows",i.modules.length,89);
  eq("86 accepted original imports",oldi.modules.length,86);
  eq("90 prospective closure",i.prospective_total_module_closure,90);
  for(const r of oldi.modules)eq("original row unchanged "+r.module,current[r.module],r);
  const pairs=Object.fromEntries(i.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  eq("binding complete pins",pairs,b.accepted_module_pins);
  const reached=new Set(),pending=[...i.direct_p196_imports];
  for(let n=0;pending.length;n++){
    if(n>5000)throw Error("Bounded graph");
    const module=pending.pop();if(reached.has(module))continue;
    test("graph accepted "+module,!!current[module]&&module!==C.module);
    if(!current[module])continue;reached.add(module);pending.push(...current[module].direct_p196_imports);
  }
  eq("exact graph",[...reached].sort(),Object.keys(current).sort());
  const nativeRows=Object.fromEntries(ni.modules.map(r=>[r.module,r])),custodyRows=Object.fromEntries(nc.modules.map(r=>[r.module,r]));
  eq("native 30",ni.modules.length,30);eq("native custody 89",nc.modules.length,89);
  eq("native verified status",nv.status,"passed");eq("native summary status",ns.status,"passed");
  eq("native verified source",nv.source_commit,native.source_commit);eq("native mode",nv.mode,"changed");eq("native schema",nv.schema,1);
  eq("native accepted keys",nv.phases.kernel_replay.accepted_module_keys,native.accepted_module_keys);
  eq("native kernel summary",nv.phases.kernel_replay,ns.phases.kernel_replay);
  eq("native selected modules",nv.phases.build.selected_module_count,2);eq("native actual audits",nv.phases.axioms.endpoint_entries_checked,26);
  for(const phase of ["rules","build","kernel_replay","axioms"])eq("native phase "+phase,nv.phases[phase].status,"passed");
  for(const [module,r]of Object.entries(nativeRows)){
    for(const key of ["source_sha256","source_bytes","object_sha256","object_bytes","direct_p196_imports"]){
      eq("native current "+module+" "+key,current[module][key],r[key]);
      eq("native custody "+module+" "+key,custodyRows[module][key],r[key]);
    }
    eq("native original source "+module,nv.source_modules_sha256[module],r.source_sha256);
    if(native.accepted_module_keys[module]){
      eq("native key "+module,r.accepted_module_key,native.accepted_module_keys[module]);
      eq("native original raw object "+module,current[module].object_git_blob,r.object_git_blob);
      eq("native original custody object "+module,current[module].object_git_blob,custodyRows[module].object_git_blob);
    }
  }
  eq("accepted union",Object.keys(pairs).sort(),[...new Set([...Object.keys(official.before),...Object.keys(nativeRows)])].sort());
  for(const [module,pin]of Object.entries(official.before))eq("ExistingPool accepted pair "+module,pairs[module],pin);
  const ep=c.existing_pool;
  eq("Root final schema",full.schema,ep.full_acceptance_schema);eq("Root final status",full.status,ep.full_acceptance_status);
  eq("peer schema",peer.schema,ep.peer_schema);eq("peer status",peer.status,ep.peer_status);
  eq("original primary status",primary.status,ep.primary_status);
  for(const key of ["FULL","full_kernel_acceptance","independent_full_accepted","all_checks_pass"])eq("Root FULL "+key,full[key],true);
  eq("peer FULL",peer.full_kernel_acceptance,true);eq("peer checks",peer.all_checks_pass,true);
  for(const key of ["module","source_commit","run_id","job_id","attempt","source_sha256","object_sha256","object_bytes","compile_receipt_sha256","accepted_imports","closure","raw_protections","normalized_protections","axioms","original_log_requests","decoder_invocations","original_artifact_reads","original_intake_closed","source_recompiles"])
    eq("Root preserves original "+key,full[key],primary[key]);
  for(const key of ["source_sha256","source_bytes","source_git_blob","object_sha256","object_bytes","object_git_blob"]){
    eq("Root identity "+key,full[key],ep[key]);eq("peer identity "+key,peer[key],ep[key]);
  }
  for(const [role,record]of Object.entries(b.existing_pool)){
    eq("original role bytes "+role,H(records[role]),{sha256:record.sha256,bytes:record.bytes});
  }
  eq("final primary pin",H(records.primary).sha256,ep.primary_sha256);
  eq("final peer pin",H(records.peer_review).sha256,full.peer_sha256);
  eq("original official pin",H(records.official).sha256,full.official_receipt_sha256);
  eq("original compile pin",H(records.compile).sha256,full.compile_receipt_sha256);
  eq("original invocation pin",H(records.invocation).sha256,peer.invocation_sha256);
  eq("official complete before after",official.before,official.after);eq("invocation complete closure",official.before,invocation.expected_closure);
  eq("official 87 closure",Object.keys(official.before).length,87);
  eq("official status",official.status,"PASS");eq("invocation status",invocation.status,"PASS");
  eq("original invocation maps",invocation.protected_before,invocation.protected_after);
  eq("original 3004 spellings",Object.keys(invocation.protected_before).length,3004);
  eq("original strict maps",compiled.protected_inputs_before,compiled.protected_inputs_after);
  eq("original strict map size",Object.keys(compiled.protected_inputs_before).length,2357);
  eq("original strict exit",compiled.returncode,0);eq("original strict status",compiled.status,"COMPILER_SUCCESS");
  eq("original strict command",compiled.command,ep.original_compile_command);
  eq("original strict compiler log",H(records.compiler_log).sha256,compiled.compiler_log_sha256);
  eq("same original compiler audit",records.compiler_log,records.audit_log);
  eq("original audit query",records.audit_query,"import "+ep.module+"\n"+ep.endpoints.map(n=>"#print axioms "+n+"\n").join(""));
  eq("original kernel log",records.kernel_log,"replaying "+ep.module+"\n");
  eq("original official endpoint order",official.endpoints,ep.endpoints);
  eq("original actual audits",invocation.ordered_axiom_audit,full.axioms);
  eq("original kernel command",official.steps[0].command,ep.original_kernel_command);
  eq("original audit command",official.steps[1].command,ep.original_audit_command);
  eq("original kernel exit",official.steps[0].returncode,0);eq("original audit exit",official.steps[1].returncode,0);
  eq("original compile memory",compiled.virtual_memory_limit_bytes,8589934592);eq("original compile time",compiled.timeout_seconds,60);
  const protectedMap={};
  const add=(path,sha)=>{
    const absolute=path.startsWith("/")?path:C.root+"/"+path;
    test("safe protected "+absolute,absolute.startsWith(C.root+"/")&&!absolute.split("/").includes("..")&&!absolute.includes("\\")&&/^[0-9a-f]{64}$/.test(sha));
    test("consistent protected "+absolute,!(absolute in protectedMap)||protectedMap[absolute]===sha);protectedMap[absolute]=sha;
  };
  for(const [path,sha]of Object.entries(invocation.protected_before))add(path,sha);
  eq("normalized original 2832",Object.keys(protectedMap).length,2832);
  for(const [path,sha]of Object.entries(compiled.protected_inputs_before))eq("retained strict protection "+path,protectedMap[path],sha);
  for(const r of base.destinations)eq("retained restoration "+r.path,protectedMap[r.path],r.sha256);
  for(const row of i.modules){add(C.root+"/"+row.source,row.source_sha256);add(C.root+"/"+row.object,row.object_sha256);}
  for(const record of Object.values(b.existing_pool))add(C.root+"/"+C.d+"/"+record.path,record.sha256);
  for(const [role,name]of [["verification","native_cnf_verification.json"],["canonical_summary","native_cnf_canonical_summary.json"],["source_inventory","accepted_native_inventory.json"],["custody_inventory","native_custody_inventory.json"]])add(C.root+"/"+C.d+"/accepted_dependencies/"+name,native[role].sha256);
  add(C.root+"/"+C.d+"/source_api_review.json",C.source_review_sha256);
  add(C.root+"/"+C.d+"/accepted_dependencies/original_source_inventory.json",c.target.source_inventory_sha256);
  const inputMap=Object.fromEntries(input.protected_files.map(r=>[r.path,r.sha256]));
  const destinationMap=Object.fromEntries(q.destinations.map(r=>[r.path,r.sha256]));
  eq("complete 2853 map",Object.keys(protectedMap).length,2853);eq("exact input protection map",inputMap,protectedMap);
  eq("exact restoration protection map",destinationMap,protectedMap);
  eq("complete input row count",input.protected_files.length,2853);eq("complete restoration row count",q.destinations.length,2853);
  eq("all original destination rows and order",q.destinations.slice(0,base.destinations.length),base.destinations);
  for(const [key,value]of Object.entries(base.contents))eq("original locator "+key,q.contents[key],value);
  for(const row of q.destinations){const payload=q.contents[row.content_key];eq("destination key "+row.path,row.content_key,row.sha256);eq("destination payload sha "+row.path,payload.sha256,row.sha256);eq("destination payload bytes "+row.path,payload.bytes,row.bytes);}
  eq("1605 payloads",Object.keys(q.contents).length,1605);eq("original artifacts",q.artifacts,base.artifacts);eq("original runtime",q.runtime,base.runtime);
  eq("fresh runtime",q.new_runtime_destination,C.root+"/"+C.d+"/hosted_runtime");
  eq("actual input inventory pin",input.import_inventory_sha256,H(F["compile_source/harness/import_inventory.json"]).sha256);
  eq("actual input requirements pin",input.requirements_sha256,H(F["requirements.json"]).sha256);
  for(const key of ["actual_object","actual_compile_receipt"])eq("unexecuted input "+key,input[key],null);
  eq("no target compilation claim",input.new_target_compile_executed,false);
  const targetObject=C.root+"/anchored_successor_normalization/native/lean/"+C.module.split(".").join("/")+".olean";
  test("new target object absent",!(targetObject in protectedMap));
  const index=j("checkout_payload_index.json"), entryMap=Object.fromEntries(index.entries.map(r=>[r.sha256,r]));
  eq("1492 checkout payloads",index.entries.length,1492);eq("1492 unique checkout payloads",Object.keys(entryMap).length,1492);
  eq("checkout byte sum",index.entries.reduce((n,r)=>n+r.bytes,0),123296223);
  eq("checkout maximum",Math.max(...index.entries.map(r=>r.bytes)),5361593);
  eq("checkout requirement pin",index.origin_requirements.sha256,H(F["requirements.json"]).sha256);
  for(const row of index.entries){test("checkout SHA "+row.sha256,/^[0-9a-f]{64}$/.test(row.sha256));test("checkout Git "+row.sha256,/^[0-9a-f]{40}$/.test(row.git_blob));test("checkout size "+row.sha256,Number.isInteger(row.bytes)&&row.bytes>=0&&row.bytes<=5361593);}
  const named={harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",workflow_sha256:"workflow.yml.draft",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",parent_source_inventory_sha256:"history/parent_source_inventory.json"};
  for(const [key,path]of Object.entries(named))eq("plan named raw "+key,p[key],H(F[path]).sha256);
  for(const key of ["first_timeout_seconds","address_space_limit_bytes","lean_threads","stack_kib"])eq("retained compiler cap "+key,p[key],{first_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144}[key]);
  eq("current contract source",contract.source_sha256,C.source_sha256);eq("current contract bytes",contract.source_bytes,7758);
  eq("current contract input",contract.execution_inputs_sha256,p.execution_inputs_sha256);
  eq("contract command",contract.command,p.compiler_command);
  eq("seven current compile files",p.compile_source_files.length,7);
  for(const row of p.compile_source_files)eq("compile file "+row.path,H(F["compile_source/"+row.path]),{sha256:row.sha256,bytes:row.bytes});
  const prior=j("history/parent_source_inventory.json");
  eq("40 unchanged source paths",prior.files.length,40);eq("source boundary commit",prior.commit,C.source_commit);
  for(const row of prior.files){if(F["history/accepted_target_source/"+row.path]!==undefined)eq("cached source body "+row.path,H(F["history/accepted_target_source/"+row.path]),{sha256:row.sha256,bytes:row.bytes});}
  const provider=F["run_first_compile.py"],restorer=F["restore_inputs.py"];
  test("coordinator exact plan literal",provider.includes("PLAN_SHA = '"+H(F["plan.json"]).sha256+"'"));
  test("both 7758-byte gates",provider.split("plan['source_sha256'], 7758").length-1===2);
  test("restorer exact requirements status",restorer.includes("requirements['status'] == '"+q.status+"'"));
  test("restorer current requirements hash",restorer.includes("REQUIREMENTS_SHA = '"+H(F["requirements.json"]).sha256+"'"));
  test("restorer current checkout index hash",restorer.includes("CHECKOUT_INDEX_SHA = '"+H(F["checkout_payload_index.json"]).sha256+"'"));
  test("installer current contract literal",F["install_new_source.py"].includes(H(F["compile_source/first_compile_contract.json"]).sha256));
  test("harness current inputs literal",F["compile_source/harness/compile_new_module.py"].includes(H(F["compile_source/harness/execution_inputs.json"]).sha256));
  for(const key of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"])eq("future plan field "+key,p[key],null);
  return {schema:"p196-original-pool-assignment-source-metadata-checks-v1",status:checks.every(r=>r.pass)?"PASS_SOURCE_METADATA_ONLY":"METADATA_CHECK_FAILED",checks:checks.length,failures:checks.filter(r=>!r.pass),records:checks,subject_calls:0,compiler_calls:0,checker_calls:0,original_intake_calls:0};
}
