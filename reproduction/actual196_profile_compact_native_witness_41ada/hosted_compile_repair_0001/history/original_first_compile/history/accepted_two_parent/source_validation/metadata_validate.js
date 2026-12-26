function validateCompactClausePreparation(I,H) {
 const checks=[]; const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const canon=x=>JSON.stringify(x,Object.keys(x).sort());
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sameMap=(a,b)=>Object.keys(a).length===Object.keys(b).length&&Object.entries(a).every(([k,v])=>b[k]===v);
 const root='/workspace/scratch/41adaf5a294f',data=I.data,p=data.plan;
 ck('source remains exact',H(I.source)===p.source_sha256&&p.source_sha256===I.sourceReview.source_sha256);
 ck('source API review actual',I.sourceReview.status==='PASS_PROFILE_COMPACT_CLAUSE_CHARACTERIZATION_SOURCE_API'&&I.sourceReview.accepted_imports===86&&I.sourceReview.target_closure===87);
 const pairs={};for(const name of ['characterization','compact']) {
  const primary=I.primaries[name],row=primary.modules[0],official=I.official[name],inv=I.invocations[name],cr=I.compiles[name],acceptance=I.acceptances[name],contract=data.contracts.groups[name];
  ck(name+' exact accepted primary',H(I.rawPrimaries[name])===contract.primary_sha256&&acceptance.primary_sha256===contract.primary_sha256);
  ck(name+' actual target source/object',row.source_sha256===acceptance.source_sha256&&row.object_sha256===acceptance.object_sha256);
  ck(name+' accepted common84',Object.keys(primary.accepted_module_pins).length===84);
  const closure={...primary.accepted_module_pins,[row.module]:{source:row.source_sha256,object:row.object_sha256}};
  ck(name+' actual official PASS',official.status==='PASS'&&inv.status==='PASS');
  ck(name+' exact85 closure',Object.keys(closure).length===85&&equal(official.before,official.after)&&equal(inv.expected_closure,official.before)&&Object.entries(closure).every(([k,v])=>equal(official.before[k],v)));
  ck(name+' successful compile',cr.status==='COMPILER_SUCCESS'&&cr.returncode===0&&cr.module===row.module&&cr.source_sha256===row.source_sha256&&cr.object_sha256===row.object_sha256);
  ck(name+' original protections unchanged',sameMap(cr.protected_inputs_before,cr.protected_inputs_after)&&sameMap(inv.protected_before,inv.protected_after));
  ck(name+' exact actual plan and wrapper',inv.plan_sha256===contract.plan_sha256&&inv.wrapper_sha256===contract.wrapper_sha256);
  for(const[k,v]of Object.entries(closure)){ck('shared accepted pair '+name+' '+k,!pairs[k]||equal(pairs[k],v));pairs[k]=v;}
 }
 ck('two accepted sibling union86',Object.keys(pairs).length===86);
 const rows=data.inventory.modules,map=Object.fromEntries(rows.map(r=>[r.module,r]));
 ck('exact86 unique inventory',rows.length===86&&Object.keys(map).length===86);
 for(const r of rows)ck('source/object pair '+r.module,pairs[r.module].source===r.source_sha256&&pairs[r.module].object===r.object_sha256);
 for(const r of I.originalInventory.modules)for(const[k,v]of Object.entries(r))ck('original import field '+r.module+' '+k,equal(map[r.module][k],v));
 const imports=I.source.split('\n').filter(l=>l.startsWith('import ')).flatMap(l=>l.split('--')[0].split(/\s+/).slice(1).filter(s=>s.startsWith('P196.')));
 ck('actual two direct imports',equal(imports,data.inventory.direct_p196_imports));
 const reached=new Set(),todo=[...imports];while(todo.length){const n=todo.pop();if(reached.has(n))continue;ck('known closure node '+n,!!map[n]);reached.add(n);todo.push(...map[n].direct_p196_imports);}
 ck('actual transitive86 target87',reached.size===86&&rows.every(r=>reached.has(r.module))&&!reached.has(data.module));
 const expected={};function add(records){for(const[n,s]of Object.entries(records)){const key=n.startsWith('/')?n:root+'/'+n;ck('consistent preserved original '+key,!expected[key]||expected[key]===s);expected[key]=s;}}
 for(const name of ['characterization','compact']){add(I.primaries[name].protected_inputs);add(I.invocations[name].protected_before);add(I.compiles[name].protected_inputs_before);}
 add(I.primaries.compact.complete_recovery_protected_inputs);
 for(const row of I.baseRequirements.destinations)add({[row.path]:row.sha256});
 for(const row of rows)add({[root+'/'+row.source]:row.source_sha256,[root+'/'+row.object]:row.object_sha256});
 ck('complete1876 original union',Object.keys(expected).length===1876&&sameMap(expected,I.originalUnion));
 for(const[group,roles]of Object.entries(data.binding.groups))for(const[role,r]of Object.entries(roles))add({[root+'/'+data.owned+'/'+r.path]:r.sha256});
 add({[root+'/'+data.owned+'/source_api_review.json']:I.sourceReviewSha});
 const inputs=Object.fromEntries(data.inputs.protected_files.map(r=>[r.path,r.sha256]));
 ck('exact1895 compile input union',Object.keys(inputs).length===data.inputs.protected_files.length&&Object.keys(inputs).length===1895&&sameMap(inputs,expected));
 const req=data.requirements;
 ck('exact restoration destinations',req.required_paths===1895&&req.destinations.length===1895&&sameMap(Object.fromEntries(req.destinations.map(r=>[r.path,r.sha256])),inputs));
 ck('exact1185 payloads',req.distinct_payloads===1185&&Object.keys(req.contents).length===1185);
 for(const r of req.destinations)ck('destination content '+r.path,r.content_key===r.sha256&&req.contents[r.sha256].sha256===r.sha256&&r.bytes===req.contents[r.sha256].bytes);
 for(const[k,v]of Object.entries(I.baseRequirements.contents))ck('original locator unchanged '+k,equal(req.contents[k],v));
 ck('three original artifacts unchanged',equal(req.artifacts,I.baseRequirements.artifacts)&&equal(req.runtime,I.baseRequirements.runtime));
 ck('new target absent from restoration',!inputs[root+'/anchored_successor_normalization/native/lean/'+data.module.replaceAll('.','/')+'.olean']&&!inputs[root+'/anchored_successor_normalization/native/lean/'+data.module.replaceAll('.','/')+'.lean']);
 ck('exact19 source inventory paths',data.parent_inventory.files.length===19&&new Set(data.parent_inventory.files.map(r=>r.path)).size===19&&data.parent_inventory.files.every(r=>typeof r.path==='string'&&!r.path.startsWith('/')&&!r.path.split('/').includes('..')));
 ck('strict resources unchanged',p.first_timeout_seconds===60&&p.per_attempt_maximum_seconds===1200&&p.address_space_limit_bytes===8589934592&&p.lean_threads===1&&p.stack_kib===262144);
 for(const key of ['first_compile_run_id','first_compile_job_id','first_compile_source_commit','first_compile_artifact_id','actual_compile_receipt','actual_object','actual_compiled_only_report','independent_hosted_review_sha256'])ck('future identity unbound '+key,p[key]===null);
 ck('one new target only',p.module_count===1&&p.endpoint_count===1&&p.hosted_target_compile_limit===1&&p.official_replays===0&&p.old_import_compiles===0&&p.old_proof_replays===0);
 return {schema:'p196-compact-clause-characterization-source-data-validation-v1',status:'PASS_INERT_SOURCE_AND_ACTUAL_PARENT_DATA',check_count:checks.length,checks,accepted_imports:86,target_closure:87,parent_protection_union:1876,protected_paths:1895,distinct_payloads:1185,metadata_only:true,subject_imports:0,AST_calls:0,restorations:0,compiler_calls:0,checker_calls:0,old_proof_replays:0,original_log_reads:0,archive_reads:0};
}
