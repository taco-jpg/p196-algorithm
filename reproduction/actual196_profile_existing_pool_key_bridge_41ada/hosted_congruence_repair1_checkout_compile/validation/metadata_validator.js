return function validateExistingPoolCheckout(V,H) {
  const checks=[];
  const ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error("Metadata check failed: "+name);};
  const equal=(name,a,b)=>ok(name,H.json(a)===H.json(b));
  const C=V.config,B=V.base,N=V.new,plan=JSON.parse(N["plan.json"].raw),r=JSON.parse(N["requirements.json"].raw),
    orig=JSON.parse(B["requirements.json"].raw),inputs=JSON.parse(N["compile_source/harness/execution_inputs.json"].raw),
    oldInputs=JSON.parse(B["compile_source/harness/execution_inputs.json"].raw),index=V.index.obj;
  for(const [p,x] of Object.entries(B)){const row=V.baseManifest.files.find(r=>r.path===p);if(row){equal("raw-parent:"+p,H.identity(x.raw),{sha256:row.sha256,bytes:row.bytes,git_blob:row.git_blob});}}
  for(const [p,x] of Object.entries(N))equal("raw-current:"+p,H.identity(x.raw),x.id);
  ok("original-counts",orig.required_paths===2355&&orig.distinct_payloads===1384&&orig.destinations.length===2355&&Object.keys(orig.contents).length===1384);
  ok("extended-counts",r.required_paths===2356&&r.destinations.length===2356&&r.distinct_payloads===1384&&Object.keys(r.contents).length===1384&&inputs.protected_files.length===2356);
  for(const row of orig.destinations)equal("original-destination:"+row.path,r.destinations.find(x=>x.path===row.path),row);
  for(const [k,row] of Object.entries(orig.contents))equal("original-locator:"+k,r.contents[k],row);
  for(const row of oldInputs.protected_files)equal("original-protection:"+row.path,inputs.protected_files.find(x=>x.path===row.path),row);
  equal("runtime-descriptor",r.runtime,orig.runtime);equal("artifact-descriptors",r.artifacts,orig.artifacts);
  equal("original-ready",r.original_runtime_ready,orig.original_runtime_ready);
  ok("fresh-runtime",r.new_runtime_destination===C.root+"/"+C.D+"/hosted_runtime"&&r.new_runtime_destination!==orig.new_runtime_destination);
  const rp=new Map(r.destinations.map(row=>[row.path,row])),ip=new Map(inputs.protected_files.map(row=>[row.path,row]));
  ok("no-path-duplicates",rp.size===2356&&ip.size===2356);
  for(const [path,row] of ip){const d=rp.get(path);ok("exact-restoration:"+path,!!d&&row.sha256===d.sha256&&row.bytes===d.bytes);const c=r.contents[d.content_key];ok("exact-content:"+path,!!c&&d.content_key===d.sha256&&c.sha256===d.sha256&&c.bytes===d.bytes);}
  const extras=r.destinations.filter(x=>!orig.destinations.some(o=>o.path===x.path));
  ok("one-new-review-alias",extras.length===1&&extras[0].path===C.root+"/"+C.D+"/source_api_review.json"&&extras[0].sha256===plan.source_api_review_sha256&&extras[0].bytes===6044);
  ok("total-bytes",r.required_bytes===orig.required_bytes+6044&&r.required_bytes===r.destinations.reduce((s,x)=>s+x.bytes,0)&&r.unique_bytes===orig.unique_bytes);
  ok("fresh-runtime-map-disjoint",r.destinations.filter(x=>x.path.startsWith(C.root+"/"+C.D+"/")).length===1);
  const inventory=JSON.parse(B["compile_source/harness/import_inventory.json"].raw);
  ok("dependency-count",inventory.modules.length===86&&new Set(inventory.modules.map(x=>x.module)).size===86);
  for(const row of inventory.modules){ok("accepted-pair:"+row.module,ip.get(C.root+'/'+row.source)?.sha256===row.source_sha256&&ip.get(C.root+'/'+row.object)?.sha256===row.object_sha256);}
  ok("unchanged-source",plan.source_sha256===C.sourceSha&&plan.source_bytes===12160&&plan.module_count===1&&plan.endpoint_count===3&&plan.endpoints.length===3&&plan.accepted_dependencies===86&&plan.target_closure===87);
  const target=C.root+"/anchored_successor_normalization/native/lean/"+plan.module.split(".").join("/");
  ok("no-new-target-input",!ip.has(target+".lean")&&!ip.has(target+".olean"));
  ok("retained-ordinals",plan.new_target_compile_ordinal===2&&plan.changed_source_compile_ordinal===1&&plan.prior_original_compiler_calls===1&&plan.current_source_first_compilation_pending===true);
  const allBundle=new Map();
  const add=row=>{ok("bundle-repository:"+row.sha256,row.repository===C.repo);const x={sha256:row.sha256,git_blob:row.blob,bytes:row.bytes};if(allBundle.has(row.sha256))equal("duplicate-carrier:"+row.sha256,allBundle.get(row.sha256),x);else allBundle.set(row.sha256,x);};
  for(const row of Object.values(r.contents)){if(row.kind==="git_blob")add(row);else if(["gzip_decode","zip_member","base64_zip_member"].includes(row.kind))add(row.carrier);}
  equal("bundle-exact-union",index.entries,[...allBundle.values()].sort((a,b)=>a.sha256<b.sha256?-1:1));
  ok("bundle-counts",index.entry_count===1271&&index.entries.length===1271&&index.total_payload_bytes===90878919&&index.maximum_payload_bytes===5361593);
  ok("bundle-tree",index.git_tree===C.bundleTree&&C.bundleTree===V.bundlePublication.tree&&V.bundlePublication.completed===1271);
  equal("index-original-requirements",index.origin_requirements.sha256,B["requirements.json"].id.sha256);
  for(const row of index.entries)ok("bundle-named-regular-path:"+row.sha256,/^[0-9a-f]{64}$/.test(row.sha256)&&/^[0-9a-f]{40}$/.test(row.git_blob)&&Number.isSafeInteger(row.bytes)&&row.bytes>=0&&row.bytes<=5361593);
  const cc=JSON.parse(N["compile_source/first_compile_contract.json"].raw);
  equal("harness-command",plan.compiler_command,cc.command);
  ok("unchanged-resource-limits",plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&cc.first_timeout_seconds===60&&cc.address_space_limit_bytes===8589934592&&cc.lean_threads===1&&cc.stack_kib===262144);
  const named={workflow_sha256:"workflow.yml.draft",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py"};
  for(const [key,path] of Object.entries(named))equal("plan-named-pin:"+key,plan[key],N[path].id.sha256);
  for(const row of plan.compile_source_files){const x=N["compile_source/"+row.path]||B["compile_source/"+row.path]||V.baseManifest.files.find(x=>x.path==="compile_source/"+row.path);const id=x.id||x;ok("compile-file:"+row.path,row.sha256===id.sha256&&row.bytes===id.bytes);}
  ok("all-seven-preparation-files",plan.compile_source_files.length===7&&new Set(plan.compile_source_files.map(x=>x.path)).size===7);
  equal("inputs-requirements-pin",inputs.requirements_sha256,N["requirements.json"].id.sha256);
  equal("inputs-inventory-pin",inputs.import_inventory_sha256,plan.inventory_sha256);
  for(const [key,path] of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json"}))equal("compile-contract-pin:"+key,cc[key],N[path].id.sha256);
  const h=N["compile_source/harness/compile_new_module.py"].raw,coord=N["run_first_compile.py"].raw,rest=N["restore_inputs.py"].raw,installer=N["install_new_source.py"].raw,guard=N["require_actual_dependencies.py"].raw,wf=N["workflow.yml.draft"].raw;
  ok("harness-current-input-literal",h.includes('if sha(extra_path)!="'+inputs.requirements_sha256+'"')===false&&h.includes('if sha(extra_path)!="'+N["compile_source/harness/execution_inputs.json"].id.sha256+'"'));
  ok("inherited-stale-input-hash-removed",!h.includes("ba315641962799f2a3aad3471c1f564ec5c1e5d9de81028f6d44fb8709d7a127"));
  ok("both-source-byte-guards",(coord.match(/plan\['source_sha256'\], 12160/g)||[]).length===2);
  ok("coordinator-plan-literal",coord.includes("PLAN_SHA = '"+N["plan.json"].id.sha256+"'"));
  ok("installer-contract-literal",installer.includes("=='"+N["compile_source/first_compile_contract.json"].id.sha256+"'"));
  ok("exact-source-guard",guard.includes("source_inventory['source_bytes'] == 12160")&&guard.includes("source_review['source_bytes'] == 12160"));
  ok("restorer-requirements-pin",rest.includes("REQUIREMENTS_SHA = '"+N["requirements.json"].id.sha256+"'"));
  ok("restorer-index-pin",rest.includes("CHECKOUT_INDEX_SHA = '"+V.index.id.sha256+"'")&&rest.includes("CHECKOUT_INDEX_BYTES = "+V.index.id.bytes)&&rest.includes("CHECKOUT_TREE = '"+C.bundleTree+"'"));
  ok("no-api-payload-fallback",!rest.includes("def blob_response(")&&!rest.includes("/git/blobs/")&&rest.includes("'http_requests': 0")&&rest.includes("'network_fallback': False"));
  ok("bounded-regular-copy",rest.includes("os.O_DIRECTORY | os.O_NOFOLLOW")&&rest.includes("stat.S_ISREG(source_stat.st_mode)")&&rest.includes("incoming.read(min(1 << 20, row['bytes'] - count + 1))")&&rest.includes("git_h.hexdigest() == row['blob']"));
  const section=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);ok("section:"+a,i>=0&&j>=0);return s.slice(i,j);};
  equal("provider-context-unchanged",section(coord,"def context(","def sanitized_environment("),section(B["run_first_compile.py"].raw,"def context(","def sanitized_environment("));
  equal("shared-http-api-byte-exact",section(coord,"def api(","def imported("),section(V.shared["run_first_compile.py"].raw,"def api(","def imported("));
  ok("safe-http-bound",coord.includes("error.read(4096)")&&coord.includes("message[:500]")&&coord.includes("'provider_http_failure': getattr(error, 'p196_http_metadata', None)"));
  ok("same-provider-requests",coord.includes("api('git/commits/' + head, token)")&&coord.includes("api('actions/runs/' + run_text, token)")&&coord.includes("api('actions/runs?head_sha=' + head + '&per_page=100', token)"));
  ok("prior-failure-before-provider",coord.indexOf("    verify_prior_transport_failure(package, plan, evidence)")<coord.indexOf("    workspace, parent_inventory, provenance = context(package, plan, evidence)"));
  const prior=JSON.parse(V.httpFailure.raw);
  ok("actual-zero-compile-failure",prior.run_id===51885548531&&prior.job_id===160414761294&&prior.source_commit==="d6796d2ddae5abaf6acfdb31abbed2a39160305d"&&prior.target_compiler_calls===0&&prior.restoration_started===false&&prior.original_intake_closed===true&&prior.original_artifact.reads===0&&prior.actual_object===null);
  equal("failure-plan-identity",plan.prior_transport_attempt.verification.sha256,V.httpFailure.id.sha256);
  ok("compile-ordinals-not-consumed-by-HTTP-failure",plan.new_target_compile_ordinal===2&&plan.changed_source_compile_ordinal===1);
  ok("read-only-workflow",wf.includes("permissions:\n  contents: read\n  actions: read\n")&&wf.includes("persist-credentials: false")&&wf.includes("branches: ["+C.branch+"]")&&wf.includes("PACKAGE: "+C.prefix));
  ok("no-current-old-path",!coord.includes(C.oldD+"'")&&!h.includes(C.oldD+'"')&&!installer.includes(C.oldD+"'"));
  ok("original-failure-contract-unchanged",plan.original_failure_contract_sha256===B["original_failure_contract.json"].id.sha256);
  for(const [path,d] of Object.entries(V.derivations)){
    let raw=B[path].raw;
    for(const op of d.operations){equal("forward-before:"+path+":"+op.label,H.identity(raw),op.before);let out="",last=0;for(const pos of op.input_positions){ok("forward-span:"+path+":"+op.label,raw.slice(pos,pos+op.old_text.length)===op.old_text);out+=raw.slice(last,pos)+op.new_text;last=pos+op.old_text.length;}raw=out+raw.slice(last);equal("forward-after:"+path+":"+op.label,H.identity(raw),op.after);}
    equal("forward-final:"+path,raw,N[path].raw);
    for(const op of [...d.operations].reverse()){for(const pos of [...op.output_positions].reverse()){ok("inverse-span:"+path+":"+op.label,raw.slice(pos,pos+op.new_text.length)===op.new_text);raw=raw.slice(0,pos)+op.old_text+raw.slice(pos+op.new_text.length);}equal("inverse-before:"+path+":"+op.label,H.identity(raw),op.before);}
    equal("inverse-final:"+path,raw,B[path].raw);
  }
  const future=["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"];
  for(const key of future)ok("future-null:"+key,plan[key]===null);
  ok("no-proof-preparation",plan.old_import_compiles===0&&plan.old_proof_replays===0&&plan.official_replays===0&&plan.fresh_imported_axiom_audits===0&&plan.solver_calls===0&&plan.native_queries===0&&plan.full_kernel_acceptance===false);
  return {schema:"p196-existing-pool-key-bridge-checkout-source-metadata-validation-v1",status:"PASS_SOURCE_METADATA_ONLY",checks_passed:checks.length,checks_failed:0,checks,subject_calls:0,AST_calls:0,decoder_calls:0,compiler_calls:0,checker_calls:0,original_intake_calls:0,restorations:0};
};