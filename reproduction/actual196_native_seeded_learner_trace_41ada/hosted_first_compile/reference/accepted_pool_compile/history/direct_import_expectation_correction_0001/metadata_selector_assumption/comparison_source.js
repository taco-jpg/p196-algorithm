function comparePoolTransportDirectImportDelta(input, describe) {
 const checks=[];
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,observed,expected)=>checks.push({id,observed,expected,pass:equal(observed,expected)});
 const pin=(id,raw,p)=>{const v=describe(raw);for(const k of ['bytes','sha256','git_blob'])check(id+'/'+k,v[k],p[k]);};
 const old=input.old,cur=input.current,e=input.edit;
 const q=JSON.parse(old['review_request.json']),m=JSON.parse(old['source_manifest.json']);
 for(const [path,raw] of Object.entries(old)){
  const r=m.files.find(x=>x.path===path)||(path==='source_manifest.json'?q.source_manifest:input.request_pin);
  pin('parent_raw/'+path,raw,r);
 }
 const a=old['run_first_compile.py'],b=cur['run_first_compile.py'];
 check('delta/from_count',a.split(e.from).length-1,1);
 check('delta/to_count',b.split(e.to).length-1,1);
 check('delta/forward',a.replace(e.from,e.to)===b,true);
 check('delta/inverse',b.replace(e.to,e.from)===a,true);
 check('delta/removed_bytes',describe(a).bytes-describe(b).bytes,86);
 const pos=a.indexOf(e.from);
 check('delta/unchanged_prefix',describe(b.slice(0,pos)),describe(a.slice(0,pos)));
 check('delta/unchanged_suffix',describe(b.slice(pos+e.to.length)),describe(a.slice(pos+e.from.length)));
 const lookup='P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture';
 const numeric='P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause';
 const target=old['compile_source/NativeLookupPoolTransport.lean.txt'];
 const direct=target.split('\n').filter(s=>s.startsWith('import ')).map(s=>s.slice(7).trim());
 check('direct/source',direct,[lookup]);
 const inv=JSON.parse(old['compile_source/harness/import_inventory.json']);
 check('direct/inventory',inv.direct_p196_imports,direct);
 check('direct/new_guard',e.to,"need(direct == inventory['direct_p196_imports'] ==\n         ['"+lookup+"'], 'Exact new direct imports')");
 const rows=inv.modules,names=rows.map(r=>r.module),by=Object.fromEntries(rows.map(r=>[r.module,r]));
 check('transitive/rows',rows.length,32);check('transitive/unique',Object.keys(by).length,32);
 check('transitive/numeric',names.filter(n=>n===numeric).length,1);
 for(const [k,v] of Object.entries({required_dependency_modules:32,accepted_dependency_modules:32,pending_full_dependency_modules:0,prospective_total_module_closure:33}))check('transitive/'+k,inv[k],v);
 const seen=new Set(),todo=direct.slice();let visits=0;
 while(todo.length){if(++visits>4096)throw Error('Finite metadata graph bound');const n=todo.pop();if(seen.has(n))continue;if(!by[n])throw Error('Unlisted metadata node');seen.add(n);todo.push(...by[n].direct_p196_imports);}
 check('transitive/reachable_single_lookup',[...seen].sort(),names.slice().sort());
 check('transitive/numeric_reachable',seen.has(numeric),true);
 const plan=JSON.parse(old['plan.json']);
 check('plan/no_coordinator_digest',old['plan.json'].includes(q.coordinator.sha256),false);
 for(const [k,v] of Object.entries({first_timeout_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,prospective_compile_protection_entries:87,checkout_payload_count:55,checkout_payload_bytes:6647199}))check('plan/'+k,plan[k],v);
 check('limits/command_seconds',plan.compiler_command[plan.compiler_command.indexOf('--seconds')+1],'60');
 check('limits/command_stack',plan.compiler_command[plan.compiler_command.indexOf('--stack-kib')+1],'262144');
 const harness=old['compile_source/harness/compile_new_module.py'];
 for(const s of ['"-j1"','f"-s{args.stack_kib}"','"-DwarningAsError=true"','resource.RLIMIT_AS,(8*1024**3,8*1024**3)'])check('limits/'+s,harness.includes(s),true);
 check('source/two_size_guards',b.split("plan['source_sha256'], 6763").length-1,2);
 const ep=JSON.parse(old['compile_source/harness/endpoint_plan.json']);
 check('source/endpoints',ep.endpoints,q.required_review_fields.endpoints);check('source/endpoint_count',ep.endpoint_count,4);
 pin('source/target',target,q.source_subject);
 const req=JSON.parse(old['requirements.json']),inputs=JSON.parse(old['compile_source/harness/execution_inputs.json']);
 check('protection/destinations',req.destinations.length,86);
 check('protection/contents',Object.keys(req.contents).length,85);
 check('protection/inputs',inputs.protected_files.length,86);
 const unchanged=['plan.json','requirements.json','compile_source/harness/import_inventory.json','compile_source/harness/execution_inputs.json','compile_source/harness/endpoint_plan.json','compile_source/harness/compile_new_module.py','compile_source/NativeLookupPoolTransport.lean.txt','print_retained_diagnostics.py','stdout_export_contract.json','owned_decoder/decode_owned_original.js','owned_decoder/binding_contract.json','owned_decoder/review_request.json','workflow.yml.draft'];
 for(const p of unchanged)check('unchanged/'+p,Object.hasOwn(cur,p),false);
 const np=describe(b);
 for(const p of ['activation_dispatch_contract.json','original_intake_contract.json']){
  const x=JSON.parse(old[p]),y=JSON.parse(cur[p]);
  for(const k of ['bytes','sha256','git_blob'])check('propagation/'+p+'/'+k,y.coordinator[k],np[k]);
  y.coordinator=x.coordinator;check('propagation/'+p+'/only_coordinator',y,x);
 }
 const dispatch=JSON.parse(cur['activation_dispatch_contract.json']);
 check('dispatch/source_literal',b.includes(dispatch.literal_source_block),true);
 check('dispatch/key_count',dispatch.exact_named_digest_keys.length,20);
 const d0=JSON.parse(old['derivations/run_first_compile.py.json']),d1=JSON.parse(cur['derivations/run_first_compile.py.json']);
 check('derivation/old_edits',d1.edits.slice(0,-1),d0.edits);check('derivation/new_edit',d1.edits.at(-1),e);
 check('derivation/operations',d1.operations,d0.operations+1);check('derivation/substitutions',d1.substitutions,d0.substitutions+1);
 for(const k of ['bytes','sha256','git_blob'])check('derivation/pin/'+k,d1.derived[k],np[k]);
 const dc=JSON.parse(JSON.stringify(d1));dc.edits.pop();dc.derived=d0.derived;dc.operations--;dc.substitutions--;check('derivation/only_delta',dc,d0);
 const s0=JSON.parse(old['derivation.json']),s1=JSON.parse(cur['derivation.json']);
 check('summary/operations',s1.operations,114);check('summary/substitutions',s1.substitutions,181);
 check('summary/other_programs',s1.programs.filter(x=>x.path!=='run_first_compile.py'),s0.programs.filter(x=>x.path!=='run_first_compile.py'));
 const row=s1.programs.find(x=>x.path==='run_first_compile.py');
 for(const k of ['bytes','sha256','git_blob'])check('summary/pin/'+k,row[k],np[k]);
 check('summary/coordinator_operations',row.operations,28);check('summary/coordinator_substitutions',row.substitutions,38);
 const sp0=JSON.parse(old['unchanged_source_spans.json']),sp1=JSON.parse(cur['unchanged_source_spans.json']);let shifted=0;
 check('spans/count',sp1.count,28);
 for(let i=0;i<sp0.spans.length;i++){
  const x=sp0.spans[i],y=sp1.spans[i],copy={...y};
  const delta=x.path==='run_first_compile.py'&&x.current_character_offset>pos?-86:0;
  if(delta)shifted++;check('spans/offset/'+i,y.current_character_offset,x.current_character_offset+delta);
  copy.current_character_offset=x.current_character_offset;check('spans/other_fields/'+i,copy,x);
  if(x.path==='run_first_compile.py')pin('spans/body/'+x.name,b.slice(y.current_character_offset,y.current_character_offset+x.bytes),x);
 }
 check('spans/shifted',shifted,4);
 const result=JSON.parse(old['validation/source_metadata_checks.json']);
 check('history/checks_total',result.checks_total,1431);check('history/checks_pass',result.checks_pass,1431);check('history/records',result.checks.length,1431);
 for(const p of ['validation/source_metadata_checks.json','validation/source_metadata_input_reference.json','metadata/validate_current_source_metadata.js'])check('history/unchanged/'+p,Object.hasOwn(cur,p),false);
 const finding=JSON.parse(input.finding);
 check('finding/guard',finding.source_span,e.from);check('finding/subject',finding.subject,input.parent_commit);
 check('finding/two_imports',finding.guard_literal,[lookup,numeric]);check('finding/exact_inventory',finding.inventory_direct_imports,direct);
 for(const path of Object.keys(cur))check('scope/subject_program/'+path,!/\.(py|js|draft)$/.test(path)||path==='run_first_compile.py',true);
 return {schema:'p196-pooltransport-direct-import-delta-comparisons-v1',status:checks.every(x=>x.pass)?'PASS_NARROW_SOURCE_AND_METADATA_DELTA_ONLY':'FAIL_NARROW_SOURCE_AND_METADATA_DELTA',parent_commit:input.parent_commit,checks_total:checks.length,checks_pass:checks.filter(x=>x.pass).length,all_checks_pass:checks.every(x=>x.pass),checks,historical_author_checks_preserved:1431,historical_author_validator_replays:0,accepted_validator_replays:0,subject_calls:0,compiler_calls:0,decoder_invocations:0,fixture_calls:0,runtime_calls:0,proof_calls:0,original_intake_calls:0,ref_mutations:0,source_only:true,execution_authorized:false};
}
