function validateSevenCellOfficialPreparation(i, h, onCheck) {
  const checks=[];
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const check=(id,ok,observed,expected)=>{const row={id,pass:ok===true,observed,expected};checks.push(row);if(onCheck)onCheck(row);};
  const eq=(id,a,b)=>check(id,same(a,b),a,b);
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
  const {build:b,original:o,donors:d}=i,c=b.constants,p=b.metadata.plan,f=b.files;
  for(const [path,r] of Object.entries(f)) {
    check('path/'+path,!path.startsWith('/')&&!path.split('/').includes('..')&&r.mode==='100644',r.mode,'100644 safe relative path');
    if(!r.alias)eq('new-body/'+path,h.pinText(r.raw),pin(r));
  }
  eq('manifest-files',b.metadata.manifest.files,Object.values(f).filter(r=>!['source_manifest.json','review_request.json','owned_decoder/review_request.json'].includes(r.path)).map(r=>({path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob,mode:r.mode})).sort((a,b)=>a.path.localeCompare(b.path)));
  eq('manifest-schema',b.metadata.manifest.schema,'p196-hosted-candidate110-seven-cell-term-split-repair1-same-object-official-only-source-manifest-v1');
  eq('actual-original-tuple',b.metadata.original_tuple,{source_commit:o.root.actual.source_commit,source_tree:o.root.actual.source_tree,operations_parent:o.root.actual.operations_parent,run_id:o.root.actual.run_id,job_id:o.root.actual.job_id,run_attempt:o.root.actual.attempt,event:o.root.actual.event,branch:o.root.actual.branch,workflow_path:o.root.actual.workflow_path});
  for(const [label,expect,actual] of [['Root',b.metadata.current_expected_Root_consumers,o.root],['peer',b.metadata.current_expected_peer_consumers,o.peer]])for(const [key,value] of Object.entries(expect))eq('strict-consumer/'+label+'/'+key,actual[key],value);
  eq('same-source',b.metadata.binding.source,o.peer.actual_source);
  eq('same-object',b.metadata.binding.object,o.peer.actual_object);
  eq('same-receipt',pin(b.metadata.binding.compiler_receipt),o.peer.actual_compile_receipt);
  eq('same-report',pin(b.metadata.binding.compiled_only_report),o.peer.actual_compiled_only_report);
  eq('current-counts',[p.accepted_dependencies,p.required_dependencies,p.target_closure,p.endpoint_count,p.protected_paths,p.original_compile_protection_entries,p.restored_paths,p.distinct_payloads,p.prospective_official_protection_entries],[13,13,14,3,44,45,63,57,79]);
  eq('planned-stages',[p.planned_new_target_compiles,p.hosted_target_compile_limit,p.planned_same_object_kernel_replays,p.planned_fresh_imported_axiom_audits,p.planned_fresh_endpoint_count],[0,0,1,1,3]);
  eq('resource-limits',[p.official_timeout_per_step,p.address_space_limit_bytes,p.lean_threads,p.stack_kib,p.warning_as_error],[60,8589934592,1,262144,true]);
  eq('future-tuple',[p.actual_source_commit,p.actual_run_id,p.actual_job_id,p.actual_attempt,p.actual_log,p.actual_archive,p.actual_kernel_receipt,p.actual_imported_axiom_receipt,p.actual_full_acceptance],[null,null,null,null,null,null,null,null,null]);
  eq('endpoints',p.endpoints,o.endpoint.endpoints);eq('endpoints-count',p.endpoints.length,3);
  eq('source-original-size',p.source_bytes,4184);eq('object-original-size',p.object_bytes,93040);
  const req=b.metadata.requirements,old=o.requirements;
  eq('original-destinations-order',req.destinations.slice(0,old.destinations.length),old.destinations);
  for(const [key,value] of Object.entries(old.contents))eq('original-content/'+key,req.contents[key],value);
  eq('bootstrap-artifacts',req.artifacts,old.artifacts);eq('bootstrap-count',req.artifacts.length,2);
  eq('required-paths',req.destinations.length,63);eq('unique-paths',new Set(req.destinations.map(r=>r.path)).size,63);
  eq('distinct-payloads',Object.keys(req.contents).length,57);
  eq('required-bytes',req.required_bytes,req.destinations.reduce((a,r)=>a+r.bytes,0));
  eq('unique-bytes',req.unique_bytes,Object.values(req.contents).reduce((a,r)=>a+r.bytes,0));
  for(const row of req.destinations){const item=req.contents[row.content_key];check('restore-binding/'+row.path,!!item&&item.sha256===row.sha256&&item.bytes===row.bytes&&row.content_key===row.sha256,{sha256:row.sha256,bytes:row.bytes},item?{sha256:item.sha256,bytes:item.bytes}:null);}
  const pairs=o.inventory.modules;
  eq('import-pair-count',pairs.length,13);eq('direct-imports',o.inventory.direct_p196_imports,['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']);
  eq('source-path-aliases',o.inventory.source_path_aliases,[]);
  const graph=Object.fromEntries(pairs.map(r=>[r.module,r])),reach=new Set(),todo=[...o.inventory.direct_p196_imports];
  while(todo.length){const name=todo.pop();if(reach.has(name))continue;if(!graph[name]){check('closure-missing/'+name,false,name,'accepted module');continue;}reach.add(name);todo.push(...graph[name].direct_p196_imports);}
  eq('actual-closure',Array.from(reach).sort(),pairs.map(r=>r.module).sort());
  const wantedClosure=Object.fromEntries(pairs.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]));
  wantedClosure[p.module]={source:p.source_sha256,object:p.object_sha256};eq('saved-report-closure',o.report.complete_closure,wantedClosure);
  for(const row of pairs)for(const [kind,key,size] of [['source','source_sha256','source_bytes'],['object','object_sha256','object_bytes']]){
    const full=c.ROOT+'/'+row[kind],got=req.destinations.find(r=>r.path===full);
    eq('accepted-pair/'+row.module+'/'+kind,got&&{sha256:got.sha256,bytes:got.bytes},{sha256:row[key],bytes:row[size]});
  }
  const idx=b.metadata.index,expected={};
  for(const value of Object.values(req.contents)){const row=value.kind==='git_blob'?value:['gzip_decode','zip_member','base64_zip_member'].includes(value.kind)?value.carrier:null;if(row)expected[row.sha256]={sha256:row.sha256,git_blob:row.blob,bytes:row.bytes};}
  eq('checkout-all-carriers',idx.entries,Object.values(expected).sort((a,b)=>a.sha256.localeCompare(b.sha256)));
  eq('checkout-count-sum-max',[idx.entries.length,idx.total_payload_bytes,idx.maximum_payload_bytes],[42,1461789,800836]);
  for(const e of o.index.entries)eq('original-checkout/'+e.sha256,expected[e.sha256],e);
  for(const e of idx.entries)eq('checkout-alias/'+e.sha256,pin(f['official_checkout_payloads/'+e.sha256]),{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob});
  const body=[];for(const e of idx.entries)body.push(...h.utf8Bytes('100644 '+e.sha256+'\0'),...Array.from(e.git_blob.match(/../g),x=>parseInt(x,16)));
  eq('checkout-tree',idx.git_tree,h.sha1Bytes([...h.utf8Bytes('tree '+body.length+'\0'),...body]));
  const stage=b.metadata.stage;eq('six-stage-files',stage.files.length,6);
  for(const row of stage.files){eq('stage-source/'+row.role,row.source,c.D+'/saved_compile_stage/'+row.destination.split('/').pop());eq('stage-destination/'+row.role,row.destination,c.STAGE+'/'+row.source.split('/').pop());eq('stage-pin/'+row.role,pin(row),pin(f['original_compile_evidence/raw_exports/'+row.role+'.raw']));}
  eq('original-protection-shape',b.metadata.shape.original_fixed_files,o.inputs.protected_files);
  const w=b.programs['official/run_same_object.py'],co=b.programs['run_first_official.py'],re=b.programs['restore_inputs.py'];
  const bound=w.slice(w.indexOf('    bound_paths = [')+19,w.indexOf('    for path in bound_paths:')).trim().replace(/\]$/,'').split(',').map(x=>x.trim()).filter(Boolean);
  const vars={STAGE:c.STAGE,STATE:c.D+'/hosted_first_compile',D:c.D,OUT:c.OD+'/hosted_official',package:'$GITHUB_WORKSPACE/'+p.package};
  const paths=bound.map(expr=>{if(expr==='target')return c.TARGET;if(expr==="target.with_suffix('.olean')")return c.TARGET.replace(/\.lean$/,'.olean');const m=expr.match(/^([A-Za-z_]+)\s*\/\s*'([^']+)'$/);if(!m||!vars[m[1]])throw Error('Unknown bounded source path expression: '+expr);return vars[m[1]]+'/'+m[2];});
  eq('wrapper-bound-paths',paths,b.metadata.shape.newly_bound_paths.map(r=>r.path));eq('wrapper-bound-count',paths.length,35);
  eq('official-union-count',new Set([...o.inputs.protected_files.map(r=>r.path),...paths]).size,79);
  for(const [path,der] of Object.entries(b.derivations)){
    let text=d[path].raw;
    for(const [n,op] of der.operations.entries()){
      const before=text;let out='',end=0;
      for(const at of op.offsets_before){check('derive-forward-span/'+path+'/'+n+'/'+at,before.slice(at,at+op.from.length)===op.from,op.from,op.from);out+=before.slice(end,at)+op.to;end=at+op.from.length;}
      out+=before.slice(end);text=out;
    }
    eq('derive-forward-pin/'+path,h.pinText(text),pin(f[path]));
    for(let n=der.operations.length-1;n>=0;n--){const op=der.operations[n],after=text;let out='',end=0;for(const at of op.offsets_after){check('derive-inverse-span/'+path+'/'+n+'/'+at,after.slice(at,at+op.to.length)===op.to,op.to,op.to);out+=after.slice(end,at)+op.from;end=at+op.to.length;}out+=after.slice(end);text=out;}
    eq('derive-inverse-pin/'+path,h.pinText(text),d[path].pin);
  }
  eq('generic-helper-exact',pin(f['official/replay_owned_module.py']),d['official/replay_owned_module.py'].pin);
  eq('git-regex-widths-coordinator',Array.from(co.matchAll(/re\.fullmatch\('\[0-9a-f\]\{(\d+)\}'/g),m=>Number(m[1])),[40,40]);
  eq('git-regex-widths-restorer',Array.from(re.matchAll(/re\.fullmatch\('\[0-9a-f\]\{(\d+)\}'/g),m=>Number(m[1])),[40,64,64,40,40,64,64]);
  const pins={restorer_sha256:'restore_inputs.py',requirements_sha256:'official_restoration_requirements.json',actual_compile_binding_sha256:'actual_compile_binding.json',original_compile_Root_acceptance_sha256:'original_compile_acceptance/Root_strict_acceptance.json',original_compile_peer_sha256:'original_compile_acceptance/independent_review.json',original_stage_materialization_sha256:'original_stage_materialization.json',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',workflow_sha256:'workflow.yml.draft',compile_contract_sha256:'compile_source/first_compile_contract.json',source_api_review_sha256:'compile_source/independent_source_API_review.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',inventory_sha256:'compile_source/harness/import_inventory.json',accepted_import_receipt_sha256:'accepted_imports.json',checkout_payload_index_sha256:'official_checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',source_Root_API_adoption_sha256:'reference/current_Root_source_API_review.json',original_custody_manifest_sha256:'original_compile_evidence/complete_custody_manifest.json',original_decoder_invocation_sha256:'original_compile_evidence/sole_decoder_invocation.json',official_wrapper_sha256:'official/run_same_object.py',official_helper_sha256:'official/replay_owned_module.py',stdout_producer_sha256:'print_retained_diagnostics.py',owned_decoder_source_sha256:'owned_decoder/decode_owned_original.js',owned_decoder_contract_sha256:'owned_decoder/binding_contract.json',expected_official_protection_shape_sha256:'expected_official_protection_shape.json',original_compile_plan_sha256:'history/original_compile_plan.json',restoration_additions_sha256:'restoration_additions.json'};
  for(const [field,path] of Object.entries(pins))eq('plan-file/'+field,p[field],f[path].sha256);
  check('coordinator-plan-pin',co.includes("PLAN_SHA = '"+f['plan.json'].sha256+"'"),f['plan.json'].sha256,'exact literal');
  eq('dispatch-key-count',b.metadata.required_dispatch_fields.length,29);
  for(const key of b.metadata.required_dispatch_fields)eq('dispatch-current/'+key,b.metadata.current_dispatch_bindings[key],key==='plan_sha256'?f['plan.json'].sha256:key==='coordinator_sha256'?f['run_first_official.py'].sha256:key==='source_manifest_sha256'?null:p[key]);
  const requiredSpans=[
    ['coordinator',co,"inventory['source_path_aliases'] == []"],
    ['coordinator',co,"[\"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\"]"],
    ['coordinator',co,"review['status'] == plan['required_review_status']"],
    ['coordinator',co,"official['fresh_endpoint_audits'] == 3"],
    ['coordinator',co,"'fresh_endpoint_audits': 3"],
    ['coordinator',co,"plan['restored_paths'] == 63"],
    ['coordinator',co,"peer['actual_compile_receipt']['sha256']"],
    ['coordinator',co,"peer['actual_compiled_only_report']['sha256']"],
    ['coordinator',co,"len(official['protected_before']) == plan['prospective_official_protection_entries'] == 79"],
    ['wrapper',w,"endpoint['endpoints'] == plan['endpoints']"],
    ['wrapper',w,"endpoint['endpoint_count'] == 3"],
    ['wrapper',w,"inventory['source_path_aliases'] == []"],
    ['wrapper',w,"fresh_endpoint_audits=3"],
    ['wrapper',w,"'fresh_endpoint_audits': 3"],
    ['wrapper',w,"helper.NS = 'P196.FoldedDFAMonitor.NativeRefinements.'"],
    ['wrapper',w,"plan['hosted_target_compile_limit'] == 0"],
    ['wrapper',w,"len(before) == 79"],
    ['restorer',re,"int('63')"],
    ['restorer',re,"len(contents) == int('57')"],
    ['restorer',re,"len(index['entries']) == 42"],
    ['restorer',re,"index['total_payload_bytes'] == 1461789"],
    ['restorer',re,"index['maximum_payload_bytes'] == 800836"],
    ['restorer',re,"'TWO_DECLARED_ARTIFACTS_MATCH'"]];
  for(const [n,text,span] of requiredSpans)check('current-executable/'+n+'/'+span,text.includes(span),span,'present');
  check('wrapper-review-status',w.includes("'"+c.required_review_status+"'"),c.required_review_status,'same status as plan');
  for(const path of ['run_first_official.py','restore_inputs.py','official/run_same_object.py'])check('no-stale-donor/'+path,!/Factored|factored|\{87\}|\{13\}|fresh_endpoint_audits.?[:=] ?4|endpoint_count'\] == 4/.test(b.programs[path]),'current scoped literals','no stale literals');
  const workflow=b.programs['workflow.yml.draft'];check('workflow-branch',workflow.includes('branches: ['+p.branch+']'),p.branch,'exact');check('workflow-path',workflow.includes(p.workflow_path),p.workflow_path,'exact');check('workflow-current-package',workflow.includes('PACKAGE: '+p.package),p.package,'exact');
  const dec=b.programs['owned_decoder/decode_owned_original.js'],prod=b.programs['print_retained_diagnostics.py'];
  const ds=dec.slice(dec.indexOf('  const selections=['),dec.indexOf('  const absentStatuses=')),ps=prod.slice(prod.indexOf('    selections = ['),prod.indexOf("    emit({'kind': 'OWNED_DIAGNOSTIC_BEGIN'"));
  const dr=Array.from(ds.matchAll(/^\s*\['([^']+)',([^\n]+)\]/gm),m=>({role:m[1],expression:m[2].replace(/,$/,'')})),pr=Array.from(ps.matchAll(/^\s*\('([^']+)', ([^\n]+), ([A-Z_a-z]+)\),/gm),m=>({role:m[1],expression:m[2],root:m[3]}));
  eq('decoder-role-count',dr.length,29);eq('producer-role-count',pr.length,29);eq('same-role-order',dr.map(r=>r.role),pr.map(r=>r.role));
  eq('contract-role-order',b.metadata.decoder_contract.roles.map(r=>r.role),dr.map(r=>r.role));
  eq('export-role-order',b.metadata.stdout_contract.roles.map(r=>r.role),pr.map(r=>r.role));
  eq('export-stages',b.metadata.stdout_contract.source_stages,{target_compiler:0,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:3});
  eq('decoder-limits',[b.metadata.decoder_contract.maximum_original_utf8_bytes,b.metadata.decoder_contract.maximum_file_bytes,b.metadata.decoder_contract.maximum_total_bytes,b.metadata.decoder_contract.chunk_bytes],[67108864,4194304,16777216,3072]);
  check('decoder-function',dec.includes('function '+c.decoder_function+'(log)'),c.decoder_function,'exact');
  check('producer-protocol',prod.includes("'"+c.protocol+"'"),c.protocol,'exact');check('decoder-protocol',dec.includes("'"+c.protocol+"'")||dec.includes('"'+c.protocol+'"'),c.protocol,'exact');
  for(const key of ['actual_source_commit','actual_run_id','actual_job_id','actual_attempt','actual_log_sha256','actual_log_bytes','actual_provider_workspace'])eq('decoder-future/'+key,b.metadata.decoder_contract[key],null);
  eq('original-runtime-catalogue',o.ready.repository_catalog_outcome,'failure');eq('original-catalogue-preserved',o.ready.whole_workflow_catalog_failure_preserved,true);
  return {schema:'p196-seven-cell-official-new-source-data-validation-v1',status:checks.every(r=>r.pass)?'PASS':'FAIL',checks:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass),records:checks,scope:'New official-only source/data relationships; no subject code or old validator was evaluated.',old_validator_replays:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_requests:0};
}
