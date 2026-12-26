function validateCanonicalKeySourceMetadata(I,describe) {
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(name,value)=>checks.push({name,pass:!!value});
 const F=I.files,S=F[I.source_path],J=p=>JSON.parse(F[p]),pin=p=>describe(F[p]);
 const inventory=J('import_inventory.json'),plan=J('endpoint_plan.json'),statements=J('endpoint_statements.json'),contract=J('semantic_contract.json');
 eq('source identity',pin(I.source_path),I.source);
 eq('only direct import',S.split('\n').filter(x=>x.startsWith('import ')),['import P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace']);
 eq('namespace',S.match(/^namespace (.+)$/m)[1],I.namespace);
 eq('end namespace',S.match(/^end (.+)$/m)[1],I.namespace);
 const names=[...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 eq('three public endpoints',names,I.endpoints.map(x=>x.name));
 eq('three fresh endpoint audit commands',[...S.matchAll(/^#print axioms (\w+)$/gm)].map(x=>x[1]),names);
 for(const e of I.endpoints){const start=S.indexOf('theorem '+e.name+' '),stop=S.indexOf(' := by',start);eq('exact endpoint type '+e.name,S.slice(start,stop),e.full_type);}
 eq('endpoint qualified names',plan.endpoints,I.endpoints.map(x=>x.qualified_name));eq('endpoint count',plan.endpoint_count,3);
 eq('endpoint statements',statements.endpoints,I.endpoints);
 for(const p of ['endpoint_plan.json','endpoint_statements.json','semantic_contract.json','source_record.json','import_inventory.json'])eq('source descriptor '+p,J(p).source,I.source);
 for(const pattern of [/\bsorry\b/,/\badmit\b/,/^axiom /m,/\bnative_decide\b/,/^unsafe /m])ok('no forbidden source form '+String(pattern),!pattern.test(S));
 for(const line of ['set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000'])ok('source option '+line,S.includes(line));
 eq('accepted count',inventory.modules.length,32);eq('pending count',inventory.pending_modules.length,3);eq('complete imports',inventory.all_import_module_count,35);eq('target closure',inventory.target_closure_module_count,36);
 eq('thirty accepted base rows unchanged',inventory.modules.slice(0,30),I.original_base_rows);
 const rows=[...inventory.modules,...inventory.pending_modules],byName=Object.fromEntries(rows.map(r=>[r.module,r])),seen=new Set(),todo=[...inventory.direct_p196_imports];
 eq('all module names distinct',Object.keys(byName).length,35);
 while(todo.length){const n=todo.pop();if(seen.has(n))continue;ok('dependency exists '+n,!!byName[n]);if(!byName[n])break;seen.add(n);todo.push(...byName[n].direct_p196_imports);}
 eq('exact reachable dependency closure',seen.size,35);
 for(const row of inventory.pending_modules){eq('pending object '+row.module,row.actual_object,null);eq('pending compile '+row.module,row.actual_compile_receipt,null);eq('pending official '+row.module,row.actual_official_receipt,null);eq('pending target compile '+row.module,row.target_compiled,false);}
 for(const [suffix,p]of [['PrefixAcceptanceContinuation','reference/prefix_root_full_acceptance.json'],['NativeSuccessorNormalization','reference/native_root_full_acceptance.json']]){
   const row=inventory.modules.find(r=>r.module.endsWith('.'+suffix)),actual=J(p);
   eq('actual FULL '+suffix,actual.full_kernel_acceptance,true);eq('actual source '+suffix,row.source_sha256,actual.source_sha256);eq('actual object '+suffix,row.object_sha256,actual.object_sha256);eq('actual object bytes '+suffix,row.object_bytes,actual.object_bytes);eq('actual full descriptor '+suffix,{bytes:row.actual_full_acceptance.bytes,sha256:row.actual_full_acceptance.sha256,git_blob:row.actual_full_acceptance.git_blob},pin(p));
 }
 const cache=J('reference/cache_root_source_api_review.json');
 eq('actual CacheTrace source API status',cache.status,'PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_SOURCE_API');eq('CacheTrace still uncompiled',cache.target_compiled,false);eq('CacheTrace raw source',pin('reference/NativeAcceptanceCacheTrace.lean.txt').sha256,cache.source_sha256);
 for(const [path,expected]of Object.entries(I.reference_pins))eq('exact retained reference '+path,pin(path),expected);
 const py=F['reference/ice_sat.py.txt'],mapping=J('python_source_mapping.json');
 eq('pinned Python identity',describe(py),mapping.python_source);
 for(const r of mapping.rows){eq('exact Python source span '+r.python,py.slice(r.start_offset,r.end_offset),F[r.reference_path]);eq('exact Python span digest '+r.python,pin(r.reference_path).sha256,r.sha256);}
 for(const row of J('proof_api_reference.json').stdlib_signatures){const body=I.stdlib[row.source_url];eq('pinned stdlib '+row.source_url+'/'+row.line,describe(body),row.source_identity);eq('exact stdlib API line '+row.line,body.split('\n')[row.line-1],row.signature_line);}
 for(const name of ['decodeCanonicalKey','canonicalReturnedId','canonicalCallCheck'])ok('concrete new definition '+name,S.includes('def '+name+' '));
 for(const name of ['request_native_word','checked_acceptance_cache_call'])ok('existing parent theorem reused '+name,S.includes(name));
 for(const key of ['actual_object','actual_compile_receipt','actual_official_receipt'])eq('target future role '+key,contract[key],null);
 eq('no selected replacement pool',contract.new_pool_selected,false);eq('no new label',contract.new_label_selected,false);eq('no native full-CNF claim',contract.whole_native_CNF_equivalence,false);eq('no Python interpreter claim',contract.python_interpreter_verified,false);eq('target source only',contract.source_only,true);eq('target compile false',contract.target_compiled,false);
 for(const key of ['subject_calls','compiler_calls','proof_calls','decoder_calls','original_intake_calls'])eq('zero subject boundary '+key,contract[key],0);
 eq('no execution authorization',contract.execution_authorized,false);
 const failed=checks.filter(x=>!x.pass);
 return {schema:'p196-native-canonical-cache-key-source-metadata-checks-v1',status:failed.length?'FAIL_SOURCE_METADATA':'PASS_SOURCE_METADATA_ONLY',check_count:checks.length,failed_count:failed.length,failed,checks,source_only:true,target_compiled:false,metadata_validator_invocations:1,subject_calls:0,compiler_calls:0,proof_calls:0,decoder_calls:0,original_intake_calls:0,execution_authorized:false};
}
