function validateLocalizedPreflightRepair(input, H, U) {
  const b=input.current, old=input.parent, checks=[];
  function need(ok, name){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
  function read(p){need(typeof b.files[p]==='string','Literal source exists '+p);return b.files[p];}
  function j(p){return JSON.parse(read(p));}
  const p=j('plan.json'), s=read('run_first_compile.py'), oldSource=old.files['run_first_compile.py'];
  const source=read('compile_source/ProfileLocalizedCompactSeparator.lean.txt');
  const mathReview=j('compile_source/independent_source_API_review.json');
  const inv=j('compile_source/harness/import_inventory.json'), ep=j('compile_source/harness/endpoint_plan.json');
  need(p.source_bytes===6302 && U(source).length===6302 && H(source)===p.source_sha256,'Actual unchanged 6302-byte mathematical source');
  need(mathReview.status==='PASS_PROFILE_LOCALIZED_COMPACT_SEPARATOR_SOURCE_API' && mathReview.module===p.module && mathReview.source_sha256===p.source_sha256 && mathReview.source_bytes===6302 && mathReview.endpoint_count===4 && mathReview.accepted_imports===85 && mathReview.target_closure===86,'Genuine mathematical review exact schema and fields');
  need(p.source_preparation_review_sha256===H(read('compile_source/independent_source_API_review.json')),'Existing source review path retains exact prior pin');
  const line=s.split('\n').find(x=>x.includes("plan['endpoints'] =="));
  const names=[...line.matchAll(/'([^']+)'/g)].map(x=>x[1]).slice(1);
  need(JSON.stringify(names)===JSON.stringify(p.endpoints) && names.length===4,'Exact four Localized endpoint literals');
  need(names.every(x=>x.startsWith('Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Localized.')),'Every endpoint has the genuine Localized namespace');
  need(!s.includes('Compact.Numeric.') && !s.includes("history/root_source_api_review.json") && !s.includes('12766'),'No remaining demonstrated stale endpoint, path or size literals');
  const sizeLines=s.split('\n').filter(x=>x.includes("plan['source_sha256'], 6302)"));
  need(sizeLines.length===2 && sizeLines.some(x=>x.includes("'source.lean.snapshot'")) && sizeLines.some(x=>x.includes('checked(TARGET')),'Both postcompile source size gates match exact source');
  const direct=['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'];
  const imports=source.split('\n').filter(x=>x.startsWith('import ')).flatMap(x=>x.split('--')[0].trim().split(/\s+/).slice(1));
  need(JSON.stringify(imports)===JSON.stringify(direct) && JSON.stringify(inv.direct_p196_imports)===JSON.stringify(direct),'Exact accepted Compact-only direct import');
  need(inv.module===p.module && inv.modules.length===85 && inv.accepted_dependency_modules===85 && inv.prospective_total_module_closure===86,'Exact 85 imports and 86 closure inventory');
  const byName=Object.fromEntries(inv.modules.map(x=>[x.module,x]));const reached=new Set(),todo=[...direct];
  while(todo.length){const n=todo.pop();if(reached.has(n))continue;need(!!byName[n],'Actual import graph member '+n);reached.add(n);todo.push(...byName[n].direct_p196_imports);}
  need(reached.size===85 && !reached.has(p.module),'Exact original transitive closure without pending modules');
  const endpointStrings=JSON.stringify(ep);for(const n of p.endpoints)need(endpointStrings.includes(n),'Prepared endpoint retains '+n);
  const literalExpectations=[
    ["MODULE = '"+p.module+"'",'module'],
    ["GROUP = 'ProfileLocalizedCompactSeparator'",'group'],
    ["D = ROOT / 'profile_localized_compact_separator/first_compile'",'owned first-compile root'],
    ["STAGING = Path('/tmp/p196_profile_localized_compact_separator_first_compile_staging')",'owned staging root'],
    ["PLAN_SHA = '"+H(read('plan.json'))+"'",'plan hash'],
    ["PROTECTED_COUNT = int('1797')",'complete protected count'],
    ["review['endpoint_count'] == 4",'review endpoint count'],
    ["plan['endpoint_count'] == 4",'plan endpoint count'],
    ["inventory['accepted_dependency_modules'] == 85",'inventory accepted count'],
    ["inventory['prospective_total_module_closure'] == 86",'inventory closure count'],
    ["len(parent_inventory['files']) == 12",'source preparation inventory count'],
    ["len(new_closure) == 86",'postcompile closure count'],
    ["Independent review of a same-object official replay and four fresh imported endpoint audits.",'future four-audit label']
  ];for(const [literal,name] of literalExpectations)need(s.includes(literal),'Coordinator literal '+name);
  const named={
    requirements_sha256:'requirements.json',restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',
    dependency_guard_sha256:'require_actual_dependencies.py',dependency_binding_sha256:'dependency_binding.json',
    acceptance_contracts_sha256:'acceptance_contracts.json',workflow_sha256:'workflow.yml.draft',
    harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',
    inventory_sha256:'compile_source/harness/import_inventory.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',
    compile_contract_sha256:'compile_source/first_compile_contract.json',parent_source_inventory_sha256:'history/parent_source_inventory.json'
  };
  for(const [key,path] of Object.entries(named))need(p[key]===H(read(path)),'Named-file plan digest '+key);
  need(p.stdout_diagnostic.sha256===H(read('print_retained_diagnostics.py')) && p.stdout_diagnostic.fixed_paths===23,'Unchanged exact 23-role diagnostic producer');
  const restorer=read('restore_inputs.py');need(restorer.includes("REQUIREMENTS_SHA = '"+p.requirements_sha256+"'"),'Restorer exact requirements literal');
  for(const [name,path,key] of [
    ['DOWNLOADER_SHA','helpers/download_bootstrap_artifacts.py','artifact_downloader_sha256'],
    ['RUNTIME_RESTORER_SHA','helpers/restore_runtime_portable.py','runtime_restorer_sha256']
  ])need(restorer.includes(name+" = '"+b.blobs[path].sha256+"'") && p[key]===b.blobs[path].sha256,'Restorer/helper digest '+name);
  const contract=j('compile_source/first_compile_contract.json'), installer=read('install_new_source.py');
  need(installer.includes(H(read('compile_source/first_compile_contract.json'))) && contract.source_sha256===p.source_sha256 && contract.source_review_sha256===p.source_api_review_sha256,'Installer exact contract/source/review pins');
  need(p.first_timeout_seconds===60 && p.address_space_limit_bytes===8589934592 && p.lean_threads===1 && p.stack_kib===262144 && p.hosted_target_compile_limit===1,'Strict original one-target resource boundary');
  need(read('plan.json')===old.files['plan.json'],'Complete original plan unchanged');
  for(const path of Object.values(named).filter(x=>x!=='plan.json'))need(read(path)===old.files[path],'Unchanged named input '+path);
  need(JSON.stringify(b.blobs).includes('849c5af056ea3109434e10fc860ef4ce307191a27b0fc57034136f3a75a3955a'),'Original downloader descriptor retained');
  const literals=[...s.matchAll(/package \/ '([^']+)'/g)].map(x=>x[1]);
  const allowedGenerated=new Set(['dispatch.json','independent_hosted_review.json','execution_evidence']);
  const declaredDirs=new Set(['compile_source']);
  const uniquePaths=[...new Set(literals)];
  for(const path of uniquePaths)need(path in b.files || path in b.blobs || allowedGenerated.has(path) || declaredDirs.has(path),'Every literal package path '+path);
  for(const row of p.compile_source_files){const path='compile_source/'+row.path;need(H(read(path))===row.sha256 && U(read(path)).length===row.bytes,'Exact seven compile-source descriptors '+path);}
  need(p.compile_source_files.length===7,'No new or omitted compile materialization');
  const pins=j('expected_source_bytes.json');for(const row of pins.files){need(typeof b.files[row.path]==='string' && H(b.files[row.path])===row.sha256 && U(b.files[row.path]).length===row.bytes,'Current expected byte descriptor '+row.path);}
  for(const [path,v] of Object.entries(old.blobs))need(JSON.stringify(b.blobs[path])===JSON.stringify(v),'Every original immutable blob descriptor retained '+path);
  let back=s;for(const e of [...input.derivation.edits].reverse()){need(back.split(e.new).length-1===e.count,'Exact reverse anchor '+e.old.slice(0,45));back=back.split(e.new).join(e.old);}
  need(back===oldSource && input.derivation.operations===3 && input.derivation.replacements===4,'Exact three-operation/four-substitution inverse');
  const actual=input.failure;need(actual.phase==='SOURCE_AND_DISPATCH_PREFLIGHT' && actual.compile_helper_invocations===0 && actual.official_replays===0 && actual.old_import_compiles===0 && actual.old_proof_replays===0,'Genuine original failure has zero target dispatch');
  need(input.records.length===23 && input.records.filter(x=>x.status==='EXACT_RAW_BYTES').length===1 && input.records.filter(x=>x.status==='ABSENT_FROM_THIS_EXECUTION').length===22,'All original diagnostic presences and absences preserved');
  return {schema:'p196-localized-preflight-source-repair-metadata-validation-v1',status:'PASS_SOURCE_METADATA_ONLY',checks:checks.length,results:checks,
    original_failed_run:51850654611,original_compile_helper_invocations:0,actual_success_inferred:false,unchanged_plan_sha256:H(read('plan.json')),
    corrected_coordinator_sha256:H(s),subject_calls:0,AST_calls:0,compiler_calls:0,checker_calls:0,guard_calls:0,restorations:0,decoder_reinvocations:0,artifact_downloads:0,archive_scans:0,ref_actions:0};
}
