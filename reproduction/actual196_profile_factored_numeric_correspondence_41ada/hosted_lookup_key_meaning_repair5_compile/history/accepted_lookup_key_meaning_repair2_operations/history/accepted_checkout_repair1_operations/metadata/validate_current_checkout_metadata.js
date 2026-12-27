function validateFactoredCheckoutRepairMetadata(input) {
  const {old, current, files, aliases, sourceTree, checkoutTree, hash} = input;
  const checks = [];
  function check(name, condition, observed) {
    checks.push({name, pass: condition === true, observed});
    if (condition !== true) throw new Error('Metadata check failed: ' + name);
  }
  const canonical = value => JSON.stringify(value, Object.keys(value || {}).sort());
  const equal = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const base = JSON.parse(old['old/requirements.json']);
  const requirements = JSON.parse(current['requirements.json']);
  const inputs = JSON.parse(current['compile_source/harness/execution_inputs.json']);
  const previousInputs = JSON.parse(old['old/compile_source/harness/execution_inputs.json']);
  const inventory = JSON.parse(old['old/compile_source/harness/import_inventory.json']);
  const endpoints = JSON.parse(old['old/compile_source/harness/endpoint_plan.json']);
  const plan = JSON.parse(current['plan.json']);
  const source = old['old/compile_source/ProfileFactoredNumericCorrespondence.lean.txt'];
  const peer = JSON.parse(old.mathematical_source_peer);
  const contract = JSON.parse(current['transport_failure_contract.json']);
  const failure = JSON.parse(old['failure/failure_verification.json']);
  const custody = JSON.parse(old['failure/custody_manifest.json']);
  const binding = JSON.parse(old['failure/actual_original_binding.json']);
  const index = JSON.parse(current['checkout_payload_index.json']);
  const transport = JSON.parse(current['checkout_transport_contract.json']);
  const exported = JSON.parse(current['stdout_export_contract.json']);
  const compileContract = JSON.parse(current['compile_source/first_compile_contract.json']);
  const map = new Map(requirements.destinations.map(r => [r.path, r]));
  check('original 2374 paths and 1399 locators', base.destinations.length === 2374 &&
    Object.keys(base.contents).length === 1399, {paths:base.destinations.length,payloads:Object.keys(base.contents).length});
  check('new counts come from data', map.size === requirements.destinations.length &&
    map.size === 2378 && map.size === requirements.required_paths &&
    Object.keys(requirements.contents).length === requirements.distinct_payloads &&
    requirements.distinct_payloads === 1402, {paths:map.size,payloads:requirements.distinct_payloads});
  for (const row of base.destinations)
    check('preserved destination ' + row.path, equal(map.get(row.path),row), row.sha256);
  for (const [key,row] of Object.entries(base.contents))
    check('preserved payload ' + key, equal(requirements.contents[key],row), row.kind);
  for (const row of requirements.destinations) {
    const payload = requirements.contents[row.content_key];
    check('exact destination content ' + row.path, payload !== undefined &&
      row.content_key === row.sha256 && row.sha256 === payload.sha256 &&
      Number.isSafeInteger(row.bytes) && row.bytes === payload.bytes, row.bytes);
  }
  check('required byte sum', requirements.required_bytes === requirements.destinations.reduce((n,r)=>n+r.bytes,0), requirements.required_bytes);
  check('unique byte sum', requirements.unique_bytes === Object.values(requirements.contents).reduce((n,r)=>n+r.bytes,0), requirements.unique_bytes);
  check('three bootstrap artifacts unchanged', equal(base.artifacts,requirements.artifacts) && requirements.artifacts.length === 3, requirements.artifacts.map(r=>r.artifact_id));
  check('pinned runtime unchanged', equal(base.runtime,requirements.runtime), requirements.runtime);
  check('old execution prefix unchanged', equal(inputs.protected_files.slice(0,2374),previousInputs.protected_files), 2374);
  check('execution count', inputs.protected_files.length === 2378 && plan.protected_paths === 2378 &&
    plan.distinct_payloads === 1402 && plan.prospective_compile_protection_entries === 2379 &&
    compileContract.protected_paths === 2378, 2378);
  for (const row of inputs.protected_files) {
    const destination = map.get(row.path);
    check('execution row ' + row.path, destination !== undefined &&
      destination.sha256 === row.sha256 && destination.bytes === row.bytes, row.sha256);
  }
  check('exact target mathematics', hash.identity(source).sha256 === plan.source_sha256 &&
    hash.identity(source).bytes === plan.source_bytes && plan.source_sha256 ===
    '8a68c9020335beccba253c29927026ca4cc023efb0f93c80780a3bb015fd07bf' && plan.source_bytes === 22414, plan.source_sha256);
  check('accepted source API', peer.status === 'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_RESOURCE_REPAIR_SOURCE_API' &&
    peer.repair_index === 2 && peer.source_sha256 === plan.source_sha256 &&
    peer.source_bytes === plan.source_bytes && peer.accepted_dependencies === 87 &&
    peer.target_closure === 88 && hash.identity(old.mathematical_source_peer).sha256 === plan.source_api_review_sha256, peer.reviewed_commit);
  const prints = [...source.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
  check('four unchanged ordered print endpoints', equal(prints,plan.endpoints.map(e=>e.split('.').at(-1))) &&
    plan.endpoints.length === 4 && plan.endpoint_count === 4, prints);
  const markers = [...source.matchAll(/^factored_decl_progress "([^"]+)"$/gm)].map(m=>m[1]);
  check('24 bounded fixed progress markers', markers.length === 24 &&
    markers.reduce((n,m)=>n+hash.utf8('P196_FACTORED_DECL '+m+'\n').length,0) === 1062 &&
    source.includes('set_option stderrAsMessages false') && source.includes('stream.flush'), {count:markers.length,bytes:1062});
  check('exact accepted inventory bytes', files['compile_source/harness/import_inventory.json'].sha256 ===
    hash.identity(old['old/compile_source/harness/import_inventory.json']).sha256, plan.inventory_sha256);
  check('87 accepted rows and 88 closure', inventory.modules.length === 87 &&
    inventory.accepted_dependency_modules === 87 && inventory.prospective_total_module_closure === 88 &&
    plan.accepted_dependencies === 87 && plan.target_closure === 88, 87);
  const byName = new Map(inventory.modules.map(r=>[r.module,r]));
  check('unique accepted module names', byName.size === 87 && !byName.has(plan.module), byName.size);
  for (const row of inventory.modules) for (const kind of ['source','object']) {
    const dest = map.get('/workspace/scratch/41adaf5a294f/'+row[kind]);
    check('accepted '+kind+' '+row.module, dest !== undefined && dest.sha256 === row[kind+'_sha256'] &&
      dest.bytes === row[kind+'_bytes'], row[kind+'_sha256']);
  }
  const reached=new Set(), todo=[...inventory.direct_p196_imports];
  while(todo.length){const name=todo.pop();if(reached.has(name))continue;check('closed import graph '+name,byName.has(name),name);reached.add(name);todo.push(...byName.get(name).direct_p196_imports);}
  check('exact reachable accepted closure', reached.size===87 && [...byName.keys()].every(n=>reached.has(n)),reached.size);
  const target='/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/'+plan.module.replaceAll('.','/')+'.lean';
  check('fresh target not pre-restored', !map.has(target) && !map.has(target.replace(/\.lean$/,'.olean')), target);
  const gitPayloads=new Map();
  for(const row of Object.values(requirements.contents)){
    const p=row.kind==='git_blob'?row:['gzip_decode','zip_member','base64_zip_member'].includes(row.kind)?row.carrier:null;
    if(p){check('same repository checkout payload '+p.sha256,p.repository===plan.repository,{git_blob:p.blob,bytes:p.bytes});const v={sha256:p.sha256,git_blob:p.blob,bytes:p.bytes};check('consistent checkout descriptor '+p.sha256,!gitPayloads.has(p.sha256)||equal(gitPayloads.get(p.sha256),v),v);gitPayloads.set(p.sha256,v);}
  }
  check('1289 exact checkout entries', gitPayloads.size===1289 && index.entries.length===1289 &&
    index.entry_count===1289 && checkoutTree.tree.filter(r=>r.type==='blob').length===1289,1289);
  const treeMap=new Map(checkoutTree.tree.filter(r=>r.type==='blob').map(r=>[r.path,r]));
  for(const row of index.entries){
    check('index equals original locator '+row.sha256,equal(gitPayloads.get(row.sha256),row),row.git_blob);
    const t=treeMap.get(row.sha256);check('published checkout tree '+row.sha256,!!t&&t.sha===row.git_blob&&t.size===row.bytes&&t.mode==='100644',row.bytes);
  }
  check('checkout total bound',index.total_payload_bytes===93944775&&index.total_payload_bytes===index.entries.reduce((n,r)=>n+r.bytes,0),index.total_payload_bytes);
  check('checkout maximum bound',index.maximum_payload_bytes===5361593&&index.maximum_payload_bytes===Math.max(...index.entries.map(r=>r.bytes)),index.maximum_payload_bytes);
  check('checkout tree all bindings',index.git_tree===checkoutTree.sha&&index.git_tree===plan.checkout_payload_tree&&
    index.git_tree===transport.checkout.git_tree&&index.git_tree==='7b93b97ec44bf4627682f944a4bb0d91f47e4e98',index.git_tree);
  check('checkout index requirements binding',index.origin_requirements.sha256===hash.identity(current['requirements.json']).sha256, index.origin_requirements);
  const restorer=current['restore_inputs.py'],coordinator=current['run_first_compile.py'];
  const constant=name=>{const m=restorer.match(new RegExp('^'+name+" = '([^']+)'$",'m'));return m?m[1]:null;};
  check('restorer checkout tree literal',constant('CHECKOUT_TREE')===index.git_tree,constant('CHECKOUT_TREE'));
  check('restorer requirements literal',constant('REQUIREMENTS_SHA')===plan.requirements_sha256,constant('REQUIREMENTS_SHA'));
  check('restorer index literal',constant('CHECKOUT_INDEX_SHA')===plan.checkout_payload_index_sha256,constant('CHECKOUT_INDEX_SHA'));
  check('restorer index byte guard',restorer.includes('CHECKOUT_INDEX_BYTES = '+hash.identity(current['checkout_payload_index.json']).bytes+'\n'),hash.identity(current['checkout_payload_index.json']).bytes);
  check('destination/content count guards',restorer.includes("int('2378') and len(contents) == int('1402')")&&
    restorer.includes("requirements['required_paths'] == int('2378')"), {paths:2378,contents:1402});
  check('all nested carrier kinds retained',restorer.includes("'gzip_decode', 'zip_member', 'base64_zip_member'") &&
    restorer.includes("elif kind == 'artifact_member':")&&restorer.includes("elif kind == 'runtime_manifest_field':"),true);
  check('same repository blob network removed',!restorer.includes('/git/blobs/')&&!restorer.includes('def blob_response(')&&
    restorer.includes('os.O_NOFOLLOW')&&restorer.includes("'network_fallback': False"),true);
  check('checkout bound before any restoration',restorer.indexOf('        restorer.bind_checkout_inputs()')<
    restorer.indexOf('        restorer.download_artifacts()'),true);
  const recipeApi=old['recipe/run_first_compile.py'].slice(old['recipe/run_first_compile.py'].indexOf('def api('),old['recipe/run_first_compile.py'].indexOf('def imported('));
  const actualApi=coordinator.slice(coordinator.indexOf('def api('),coordinator.indexOf('def imported('));
  check('accepted HTTP error function byte exact',actualApi===recipeApi,hash.identity(actualApi));
  check('HTTP metadata retained in failure',coordinator.includes("'provider_http_failure': getattr(error, 'p196_http_metadata', None)"),true);
  check('no HTTP retry introduced',actualApi.includes('        raise\n')&&!actualApi.includes('retry(')&&
    actualApi.includes('error.read(4096)')&&actualApi.includes('message[:500]'),true);
  check('closed original failure exact',failure.status==='HOSTED_PREFLIGHT_HTTP403_BEFORE_RESTORATION_OR_COMPILATION'&&
    failure.source_commit===contract.original_activation&&failure.run_id===contract.original_run_id&&failure.job_id===contract.original_job_id&&
    failure.original_log_acquisitions===1&&failure.original_decoder_invocations===1&&failure.original_intake_closed===true&&
    failure.target_compiler_calls===0&&failure.restoration_started===false&&failure.source_installation_started===false,contract.original_activation);
  check('original custody counters',custody.original_log_acquisitions===1&&custody.original_decoder_invocations===1&&custody.original_intake_closed===true&&custody.artifact.reads===0,1);
  check('pre-decode binding remains historical',binding.status==='ACTUAL_ORIGINAL_LOG_BOUND_PENDING_SINGLE_DECODER'&&binding.original_log_reads===1&&binding.decoder_invocations===0&&binding.actual_original_log_sha256===custody.log_sha256,0);
  check('failure endpoint honestly unknown',contract.first_failing_relative_endpoint==='UNKNOWN_NOT_EXPORTED_BY_ORIGINAL_SOURCE'&&contract.failure_cause==='UNDETERMINED',contract.first_failing_relative_endpoint);
  for(const r of contract.added_protections){check('added package alias '+r.package.path,files[r.package.path].sha256===r.package.sha256&&files[r.package.path].bytes===r.package.bytes,r.package.sha256);const d=map.get(r.destination);check('added restored alias '+r.destination,!!d&&d.sha256===r.package.sha256&&d.bytes===r.package.bytes,r.package.bytes);}
  check('original requirements evidence pin',files[contract.original_requirements.path].sha256===hash.identity(old['old/requirements.json']).sha256,contract.original_requirements.sha256);
  const fieldPaths={workflow_sha256:'workflow.yml.draft',harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',inventory_sha256:'compile_source/harness/import_inventory.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',compile_contract_sha256:'compile_source/first_compile_contract.json',dependency_guard_sha256:'require_actual_dependencies.py',dependency_binding_sha256:'dependency_binding.json',acceptance_contracts_sha256:'acceptance_contracts.json',requirements_sha256:'requirements.json',restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',transport_failure_contract_sha256:'transport_failure_contract.json',stdout_export_contract_sha256:'stdout_export_contract.json',source_api_review_sha256:'compile_source/independent_source_API_review.json'};
  for(const[k,path]of Object.entries(fieldPaths))check('plan digest '+k,plan[k]===files[path].sha256,{path,sha256:plan[k]});
  check('execution requirements digest',inputs.requirements_sha256===files['requirements.json'].sha256,inputs.requirements_sha256);
  for(const r of plan.compile_source_files)check('compile file '+r.path,files['compile_source/'+r.path].sha256===r.sha256&&files['compile_source/'+r.path].bytes===r.bytes,r.sha256);
  check('installer contract pin',current['install_new_source.py'].includes(files['compile_source/first_compile_contract.json'].sha256)&&current['install_new_source.py'].includes("contract['protected_paths']==2378"),true);
  check('harness execution input pin',current['compile_source/harness/compile_new_module.py'].includes(files['compile_source/harness/execution_inputs.json'].sha256),true);
  const bindingBlock=coordinator.slice(coordinator.indexOf('    bindings = '),coordinator.indexOf('    for key, value in bindings.items():'));
  const digests=[...bindingBlock.matchAll(/'([a-z_]+sha256)'\s*:/g)].map(m=>m[1]);
  check('twenty actual named dispatch digests',digests.length===20&&new Set(digests).size===20,digests);
  for(const name of digests)check('dispatch selector '+name,['plan_sha256','coordinator_sha256','source_manifest_sha256'].includes(name)||typeof plan[name]==='string',name);
  check('provider gates retained',coordinator.includes("listing['total_count'] < 100")&&coordinator.includes("run['run_attempt'] == 1")&&coordinator.includes("[row['sha'] for row in commit['parents']] == [dispatch['expected_parent']]")&&coordinator.includes("len(matching) <= 1"),true);
  check('strict unchanged resource limits',plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&coordinator.includes("'-j1', '-s262144', '-DwarningAsError=true'"),{seconds:60,address_space:8589934592,threads:1,stack:262144});
  check('no live workflow source',!Object.keys(current).some(p=>p.startsWith('.github/workflows/'))&&current['workflow.yml.draft'].includes('contents: read\n  actions: read'),true);
  check('23 bounded protocol roles',exported.fixed_roles.length===23&&exported.files_planned===23&&exported.maximum_file_bytes===2097152&&exported.maximum_total_bytes===8388608&&exported.chunk_bytes===3072,23);
  check('new full input decoder contract',exported.maximum_original_log_utf8_bytes===67108864&&exported.decoder_must_check_utf8_cap_before_split_or_json===true&&exported.matching_decoder_source_review_commit===null,67108864);
  for(const key of ['actual_source_commit','actual_run_id','actual_job_id','actual_run_attempt','actual_log_sha256','actual_artifact_id'])check('future protocol slot '+key,exported[key]===null,null);
  for(const key of ['first_compile_run_id','first_compile_job_id','first_compile_source_commit','first_compile_artifact_id','actual_compile_receipt','actual_object','actual_compiled_only_report','independent_hosted_review_sha256','actual_new_source_commit','actual_new_run_id','actual_new_job_id','actual_new_attempt','matching_decoder_source_review'])check('future plan slot '+key,plan[key]===null,null);
  const originalSourceInventory=JSON.parse(old['old/history/parent_source_inventory.json']);
  const smap=new Map(sourceTree.tree.filter(r=>r.type==='blob').map(r=>[r.path,r]));
  check('108 source preparation files',originalSourceInventory.files.length===108&&smap.size===108,108);
  for(const row of originalSourceInventory.files){const r=smap.get(row.path);check('source tree identity '+row.path,!!r&&r.sha===row.git_blob&&r.size===row.bytes,row.git_blob);}
  for(const path of ['helpers/download_bootstrap_artifacts.py','helpers/restore_runtime_portable.py'])
    check('exact required helper alias '+path,!!files[path],files[path].sha256);
  const guard=current['require_actual_dependencies.py'];
  for(const m of guard.matchAll(/pinned_json\(package,\s*'([^']+)'/g))check('guard literal input '+m[1],!!files[m[1]],m[1]);
  check('no current compiler or acceptance asserted',plan.current_source_compiler_invocations_before_new_job===0&&plan.full_kernel_acceptance===false&&plan.execution_authorized===false&&plan.source_only===true,true);
  return {schema:'p196-factored-checkout-repair1-source-metadata-validation-v1',status:'PASS_CURRENT_METADATA_ONLY',checks,check_count:checks.length,failed_checks:0,all_checks_pass:true,subject_evaluations:0,old_validator_replays:0,compiler_calls:0,decoder_calls:0,original_calls:0,activation_calls:0};
}
