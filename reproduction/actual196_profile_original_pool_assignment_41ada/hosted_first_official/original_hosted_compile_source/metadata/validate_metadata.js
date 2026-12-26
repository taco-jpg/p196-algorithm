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
  const pendingName=ep.module, historicalPending=custodyRows[pendingName];
  eq("historical custody schema",nc.schema,"p196-original-pool-assignment-source-dependency-inventory-v1");
  eq("historical custody status",nc.status,"SOURCE_DEPENDENCY_CLAUSERULES_CUSTODY_BOUND_EXISTINGPOOL_PENDING");
  eq("historical custody module",nc.module,C.module);
  eq("historical custody source",nc.source_sha256,C.source_sha256);
  eq("historical custody source bytes",nc.source_bytes,7758);
  eq("historical custody direct imports",nc.direct_p196_imports,i.direct_p196_imports);
  for(const key of ["accepted_source_bound_import_modules","available_accepted_source_object_pairs"]){
    eq("historical exact accepted count "+key,nc[key],88);test("historical integer count "+key,Number.isInteger(nc[key]));
  }
  eq("historical prospective imports",nc.prospective_import_module_count,89);
  eq("historical prospective closure",nc.prospective_total_module_closure,90);
  eq("historical all-carriers flag remains false",nc.all_actual_object_carriers_bound,false);
  eq("historical pending imports",nc.pending_import_modules,[pendingName]);
  eq("historical pending objects",nc.pending_new_original_objects,[pendingName]);
  eq("historical missing carriers",nc.missing_original_object_carriers,[]);
  eq("historical original base unchanged",nc.original_86_rows_unchanged,true);
  for(const key of ["old_import_compiles","old_import_replays","target_compile_calls","target_official_calls"]){
    eq("historical zero "+key,nc[key],0);test("historical integer zero "+key,Number.isInteger(nc[key]));
  }
  eq("historical complete current module set",Object.keys(custodyRows).sort(),Object.keys(current).sort());
  eq("historical sole unresolved object",nc.modules.filter(r=>r.object_sha256===null||r.object_bytes===null).map(r=>r.module),[pendingName]);
  for(const key of ["object_sha256","object_bytes","object_git_blob","actual_strict_acceptance","actual_full_acceptance"]){
    test("historical pending key present "+key,Object.prototype.hasOwnProperty.call(historicalPending,key));
    eq("historical pending exact null "+key,historicalPending[key],null);
  }
  eq("historical pending source status",historicalPending.source_status,"REPAIRED_SOURCE_API_PEER_PASSED_STRICT_AND_FULL_PENDING");
  eq("historical pending no compile",historicalPending.source_recompile,false);
  eq("historical pending no replay",historicalPending.import_replay,false);
  for(const key of ["source_sha256","source_bytes","source_git_blob","direct_p196_imports"])
    eq("historical pending same accepted source "+key,historicalPending[key],current[pendingName][key]);
  for(const r of nc.modules){
    if(r.module===pendingName)continue;
    test("historical actual object hash "+r.module,typeof r.object_sha256==="string"&&/^[0-9a-f]{64}$/.test(r.object_sha256));
    test("historical actual object bytes "+r.module,Number.isInteger(r.object_bytes)&&r.object_bytes>0);
    for(const key of ["source_sha256","source_bytes","object_sha256","object_bytes","direct_p196_imports"])
      eq("historical preserved accepted pair "+r.module+" "+key,r[key],current[r.module][key]);
  }
  const guardSource=F["require_actual_dependencies.py"];
  test("current guard explicitly accepts immutable false flag",guardSource.includes("native_custody['all_actual_object_carriers_bound'] is False"));
  test("superseded all-carriers true predicate absent",!guardSource.includes("native_custody['all_actual_object_carriers_bound'] is True"));
  for(const key of ["source_sha256","source_bytes","source_git_blob","object_sha256","object_bytes","object_git_blob"])
    eq("current ExistingPool FULL descriptor "+key,current[pendingName][key],ep[key]);
  const fc=j("original_failure_contract.json"),fv=j(fc.verification.path),ff=j(fc.failure.path);
  eq("failure contract named plan hash",H(F["original_failure_contract.json"]).sha256,p.original_failure_contract_sha256);
  eq("failure contract schema",fc.schema,"p196-original-pool-assignment-preflight-repair-original-failure-contract-v1");
  eq("failure contract status",fc.status,"PINNED_ORIGINAL_ZERO_COMPILER_FAILURE_NO_RETRY");
  eq("failure exact source",fc.source_commit,"f9d8f4af071ea54c6a869a293dfef343a8c90c06");
  eq("failure exact source parent",fc.source_parent_commit,"90721a23f5d530402723b2b2f8ba26e6d8213925");
  eq("failure exact run",fc.run_id,51916582752);eq("failure exact job",fc.job_id,160513789451);eq("failure original attempt",fc.attempt,1);
  for(const role of ["failure","verification"])eq("failure original raw "+role,H(F[fc[role].path]),{sha256:fc[role].sha256,bytes:fc[role].bytes});
  eq("original verification schema",fv.schema,"p196-original-pool-first-compile-preflight-failure-verification-v1");
  eq("original verification status",fv.status,"ORIGINAL_PREFLIGHT_FAILURE_RETAINED_NO_COMPILER_OR_PROOF_ACCEPTANCE");
  eq("original verification accepted",fv.all_checks_pass,true);
  for(const key of ["source_commit","run_id","job_id","attempt"])eq("original verified identity "+key,fv[key],fc[key]);
  eq("original verification failure body",fv.original_failure,ff);eq("original failure pin",fv.original_failure_sha256,fc.failure.sha256);
  eq("original cause remains unknown",fv.diagnostic_cause,"UNKNOWN_RUNTIMEERROR_PREFLIGHT_DETAIL_NOT_EXPORTED");
  eq("original compiler invocations",fv.compiler_helper_invocations,0);
  eq("original no receipt",fv.actual_compiler_receipt,null);eq("original no object",fv.actual_object,null);
  eq("original no proof acceptance",fv.proof_acceptance,false);eq("original no FULL",fv.full_kernel_acceptance,false);
  eq("original log acquisition closed",fv.original_log_requests,1);eq("original decode closed",fv.decoder_invocations,1);
  eq("original artifact unread",fv.original_artifact_reads,0);eq("original artifact identity",fv.artifact.id,17899078444);
  eq("original intake closed",fv.original_intake_closed,true);eq("original same-head forbidden",fv.same_head_replay_authorized,false);
  eq("original failure status",ff.status,"INCOMPLETE_REQUIRES_EXPLICIT_REVIEW");
  eq("original failure phase",ff.phase,"SOURCE_AND_DISPATCH_PREFLIGHT");eq("original failure class",ff.error_class,"RuntimeError");
  for(const key of ["compile_helper_invocations","official_replays","old_import_compiles","old_proof_replays"])eq("original failure zero "+key,ff[key],0);
  eq("original HTTP unknown",ff.http_status,null);eq("original provider metadata absent",ff.provider_http_failure,null);
  eq("original automatic retry forbidden",ff.no_automatic_retry,true);
  eq("original actual compile inference forbidden",ff.actual_compile_status_must_be_read_from_retained_original_stage,true);
  test("failure guard before dependency module",provider.indexOf("require_original_failure(package, plan, provenance)\n")<provider.indexOf("guard_source = checked"));
  test("failure digest in actual dispatch",provider.includes("'original_failure_contract_sha256': plan['original_failure_contract_sha256']"));
  const locationStart=provider.indexOf("def source_locations(error, package):\n"),locationEnd=provider.indexOf("def sanitized_environment():\n",locationStart);
  test("bounded trace helper exists",locationStart>=0&&locationEnd>locationStart);
  const locationSource=provider.slice(locationStart,locationEnd);
  eq("exact bounded trace helper",H(locationSource).sha256,"721e60cc978f4d3b640ab9568ecbf254b1ba8c37b06ec84463521d5209993684");
  test("trace traversal bound",locationSource.includes("visited < 64 and len(records) < 8"));
  test("trace only three scalar fields",locationSource.includes("records.append({'source': basename, 'function': function, 'line': line})"));
  test("trace does not read values or source lines",!/(f_locals|f_globals|linecache|format_exc|format_exception|os\.environ|read_text|read_bytes|repr\()/.test(locationSource));
  eq("trace plan bound",p.failure_source_locations,{maximum_emitted_frames:8,maximum_traceback_walk_frames:64,allowed_source_basenames:["run_first_compile.py","require_actual_dependencies.py"],record_fields:["source","function","line"],maximum_function_characters:128,values_or_source_lines_exported:false});
  eq("unchanged reviewed producer",H(F["print_retained_diagnostics.py"]).sha256,"ed7489bcfb0a7e77e1157a43706a85507891d5b5d6dbcf2319592e3fab627b78");
  eq("unchanged reviewed decoder",H(F["reference/accepted_owned_decoder.js"]).sha256,"a66e3c76ffd1e42a2fdeaf91b1774ae5751003c4bda8055e66e6485863fd55de");
  eq("unchanged reviewed decoder contract",H(F["reference/accepted_owned_decoder_contract.json"]).sha256,"463f0d5191776261a4146aad31650139bb6c8d108bc91e0d84d229cfc2313bee");
  eq("genuine decoder peer",H(F["reference/accepted_owned_decoder_review.json"]).sha256,"6b993eb7b30426205631152c67a11fce5136bb2f311d3c4e8cd185e60fac16b8");
  eq("fresh decoder actual binding remains null",p.owned_stdout_decoder.actual_binding,null);
  eq("fresh decoder calls remain zero",p.owned_stdout_decoder.decoder_invocations,0);
  return {schema:"p196-original-pool-assignment-source-metadata-checks-v1",status:checks.every(r=>r.pass)?"PASS_SOURCE_METADATA_ONLY":"METADATA_CHECK_FAILED",checks:checks.length,failures:checks.filter(r=>!r.pass),records:checks,subject_calls:0,compiler_calls:0,checker_calls:0,original_intake_calls:0};
}
