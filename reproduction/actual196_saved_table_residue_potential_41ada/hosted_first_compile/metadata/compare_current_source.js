function verifyResidueSource(I,H){
const{C,D,A,P,R,S,E,F}=I,q=[],ds=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),t=(id,p)=>q.push({id,pass:!!p}),o=p=>JSON.parse(F.raws[p]),has=(p,s)=>t('literal:'+p+':'+s,P.programs[p].includes(s));
const plan=P.plan,req=o('requirements.json'),exec=o('compile_source/harness/execution_inputs.json'),inv=o('compile_source/harness/import_inventory.json'),si=o('reference/accepted_source_inventory.json'),ix=o('checkout_payload_index.json'),shape=o('expected_official_protection_shape.json'),oldReq=JSON.parse(D['requirements.json'].raw),source=F.raws['compile_source/'+C.name+'.lean.txt'];
t('source_exact',eq(H.pinText(source),C.source));
t('direct_Core_import',eq(source.split('\n').filter(x=>x.startsWith('import ')),['import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']));
t('three_axiom_prints',eq(source.split('\n').filter(x=>x.startsWith('#print axioms ')),C.endpoints.map(x=>'#print axioms '+x)));
t('thirteen_rows_unchanged',eq(inv.modules,JSON.parse(D['compile_source/harness/import_inventory.json'].raw).modules)&&eq(si.modules,JSON.parse(D['reference/accepted_source_inventory.json'].raw).modules));
t('28_prior_paths_unchanged',eq(req.destinations.slice(0,28),oldReq.destinations.slice(0,28)));
for(const r of oldReq.destinations.slice(0,28))t('prior_locator:'+r.path,eq(req.contents[r.content_key],oldReq.contents[r.content_key]));
t('36_paths_and_payloads',req.required_paths===36&&req.destinations.length===36&&new Set(req.destinations.map(x=>x.path)).size===36&&req.distinct_payloads===36&&Object.keys(req.contents).length===36);
t('exact_byte_sums',req.required_bytes===req.destinations.reduce((n,x)=>n+x.bytes,0)&&req.unique_bytes===Object.values(req.contents).reduce((n,x)=>n+x.bytes,0));
t('runtime_and_artifacts_unchanged',eq(req.runtime,oldReq.runtime)&&eq(req.artifacts,oldReq.artifacts));
const projected=req.destinations.map(({path,bytes,sha256})=>({path,sha256,bytes}));
t('current_protection_maps',eq(exec.protected_files,projected)&&eq(shape.original_fixed_files,projected)&&eq(shape.original_fixed_paths,projected));
t('37_compile_59_official',plan.prospective_compile_protection_entries===37&&shape.original_fixed_count===36&&shape.newly_bound_count===23&&shape.expected_complete_count===59&&new Set(projected.concat(shape.newly_bound_paths).map(x=>x.path)).size===59);
for(const r of req.destinations){const c=req.contents[r.content_key];t('locator:'+r.path,c&&c.sha256===r.sha256&&c.bytes===r.bytes&&r.content_key===r.sha256);}
for(const [dest,path,p]of A.evidence){const r=req.destinations.find(x=>x.path.endsWith('/first_compile/'+dest));t('evidence:'+dest,r?.sha256===p.sha256&&r?.bytes===p.bytes&&F.rows[path]?.git_blob===p.git_blob);}
const gr=Object.values(req.contents).filter(x=>x.kind==='git_blob').map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256<b.sha256?-1:1);
t('checkout_rows',eq(ix.entries,gr)&&ix.entry_count===21);
t('checkout_sum_max',ix.total_payload_bytes===1277840&&ix.maximum_payload_bytes===800836&&ix.total_payload_bytes===gr.reduce((n,x)=>n+x.bytes,0));
for(const r of gr)t('checkout:'+r.sha256,F.rows['checkout_payloads/'+r.sha256]?.git_blob===r.git_blob&&F.rows['checkout_payloads/'+r.sha256]?.bytes===r.bytes);
const tb=[];for(const r of gr){tb.push(...H.utf8Bytes('100644 '+r.sha256+'\0'));for(let k=0;k<40;k+=2)tb.push(parseInt(r.git_blob.slice(k,k+2),16));}
t('checkout_tree',H.sha1Bytes([...H.utf8Bytes('tree '+tb.length+'\0'),...tb])===ix.git_tree&&ix.git_tree===plan.checkout_payload_tree);

const ac=o('acceptance_contracts.json'),sv=JSON.parse(S.raw),ev=JSON.parse(E.raw),binding=o('dependency_binding.json');
for(const [label,ct,val]of [['static',ac.source_api,sv],['API',ac.source_api_evidence,ev],['Root',ac.Root_source_api,R.value]])for(const [k,x]of Object.entries(ct.required_fields))t(label+'_selector:'+k,k in val&&eq(val[k],x));
t('historical_static_status_preserved',sv.status==='BOUNDED_SOURCE_REVIEW_COMPLETE_EXACT_API_BINDINGS_PENDING'&&R.value.status==='PASS_SAVED_TABLE_RESIDUE_POTENTIAL_0001_SOURCE_API');
t('API_source_and_prior_review',ev.subject.sha256===C.source.sha256&&ev.prior_audit.sha256===S.pin.sha256&&ev.prior_audit.replayed===false);
t('Root_binds_both_reviews',eq(R.value.independent_static_review,S.pin)&&eq(R.value.independent_API_evidence_delta,E.pin));
t('Root_source_scope',eq(R.value.source,C.source)&&R.value.module===C.module&&eq(R.value.ordered_endpoints,A.fullEndpoints)&&R.value.accepted_dependencies===13&&R.value.target_closure===14);
for(const [role,ct]of [['source_api_review',ac.source_api],['source_api_evidence',ac.source_api_evidence],['Root_source_api_review',ac.Root_source_api]]){const d=ct.actual_review;t('descriptor:'+role,Object.keys(d).sort().join(',')==='bytes,path,sha256'&&eq(d,binding[role])&&F.rows[d.path]?.sha256===d.sha256&&F.rows[d.path]?.bytes===d.bytes);}
for(const [k,p]of Object.entries(P.mapping))t('plan_pin:'+k,plan[k]===F.rows[p].sha256);
for(const r of plan.compile_source_files)t('compile_input:'+r.path,eq({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},H.pinText(F.raws['compile_source/'+r.path])));
const pi=o('history/parent_source_inventory.json');
t('parent_boundary',pi.commit===C.source_commit&&pi.prefix===C.source_prefix&&pi.files.length===8&&plan.parent_source_files===8);
t('all_current_source_descriptors',[plan,inv,binding,o('compile_source/first_compile_contract.json')].every(x=>x.source_sha256===C.source.sha256&&x.source_bytes===C.source.bytes));
t('current_endpoints',plan.endpoint_count===3&&eq(plan.endpoints,A.fullEndpoints)&&plan.planned_fresh_endpoint_count===3);
t('exact_limits',plan.first_timeout_seconds===120&&plan.official_kernel_timeout_seconds===120&&plan.fresh_axiom_audit_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144&&plan.warning_as_error===true);
t('actuals_unbound',[plan.actual_source_commit,plan.actual_run_id,plan.actual_job_id,plan.actual_compile_receipt,plan.actual_object,plan.actual_kernel_receipt,plan.actual_axiom_receipt].every(x=>x===null)&&plan.full_kernel_acceptance===false&&plan.execution_authorized===false);
t('one_each_stage',plan.planned_new_target_compiles===1&&plan.planned_same_object_kernel_replays===1&&plan.planned_fresh_imported_axiom_audits===1&&plan.old_import_compiles===0&&plan.old_proof_replays===0);
const literals={
'restore_inputs.py':["CHECKOUT_INDEX_BYTES = "+F.rows['checkout_payload_index.json'].bytes,"CHECKOUT_TREE = '"+ix.git_tree+"'","index['entry_count'] == 21","index['total_payload_bytes'] == 1277840","index['maximum_payload_bytes'] == 800836","requirements['required_paths'] == int('36')",F.rows['requirements.json'].sha256,F.rows['checkout_payload_index.json'].sha256],
'compile_source/harness/compile_new_module.py':[F.rows['compile_source/harness/execution_inputs.json'].sha256,'len(rows)!=36 or len({row["path"] for row in rows})!=36','"-j1"','"-DwarningAsError=true"','resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))','timeout=args.seconds','default=120'],
'install_new_source.py':[F.rows['compile_source/first_compile_contract.json'].sha256,C.source_commit,C.source.sha256,"contract['protected_paths']==36",sv.status],
'run_first_compile.py':["PROTECTED_COUNT = int('36')",F.rows['plan.json'].sha256,C.source.sha256,S.pin.sha256,"plan['source_bytes'] == 33046","len(parent_inventory['files']) == 8","'--seconds', '120'","'compile_helper.log', 240","'official_wrapper.log', 300","'fresh_endpoint_audits': 3","['fresh_endpoint_audits'] == 3"],
'official/run_same_object.py':["SOURCE_BYTES = 33046",C.source.sha256,F.rows['official/replay_owned_module.py'].sha256,"len(original) == int('37')","len(before) == int('59')","[step['timeout_seconds'] for step in steps] == [120, 60]","fresh_endpoint_audits=3","'fresh_endpoint_audits': 3","'timeout_seconds': step['timeout_seconds']"],
'official/replay_owned_module.py':["STEP_TIMEOUTS={'official_kernel_replay':120,'imported_axiom_audit':60}","timeout=STEP_TIMEOUTS[kind]","'timeout_seconds':STEP_TIMEOUTS[kind]","'stage_timeout_seconds':dict(STEP_TIMEOUTS)"]};
for(const [p,ls]of Object.entries(literals))for(const s of ls)has(p,s);
const ct=o('compile_source/first_compile_contract.json');t('compile_contract_hashes',ct.harness_sha256===F.rows['compile_source/harness/compile_new_module.py'].sha256&&ct.execution_inputs_sha256===F.rows['compile_source/harness/execution_inputs.json'].sha256&&ct.source_review_sha256===S.pin.sha256&&ct.source_API_evidence_sha256===E.pin.sha256&&ct.Root_source_API_review_sha256===R.pin.sha256);
for(const n of ['download_bootstrap_artifacts.py','restore_runtime_portable.py'])t('helpers:'+n,F.rows[n]?.git_blob===F.rows['helpers/'+n]?.git_blob);
t('read_only_workflow',P.programs['workflow.yml.draft'].includes('  contents: read\n  actions: read')&&!P.programs['workflow.yml.draft'].includes('contents: write'));

for(const [path,ops]of Object.entries(P.edits)){
 let current=D[path].raw;const positioned=[];
 for(const op of ops){const starts=[];let at=0;while((at=current.indexOf(op.before,at))!==-1){starts.push(at);at+=op.before.length;}t('edit:'+path+':'+positioned.length,starts.length===op.occurrences);const afters=starts.map((x,i)=>x+i*(op.after.length-op.before.length));current=current.split(op.before).join(op.after);positioned.push({...op,offset_unit:'UTF16_CODE_UNITS',before_offsets:starts,after_offsets:afters});}
 t('forward:'+path,current===P.programs[path]);let back=current;
 for(const op of positioned.slice().reverse())for(const at of op.after_offsets.slice().reverse()){if(back.slice(at,at+op.after.length)!==op.after)throw Error('inverse location '+path);back=back.slice(0,at)+op.before+back.slice(at+op.after.length);}
 t('inverse:'+path,back===D[path].raw);ds.push({path,donor:D[path].pin,current:H.pinText(P.programs[path]),operation_count:ops.length,substitution_count:ops.reduce((n,x)=>n+x.occurrences,0),forward_exact:current===P.programs[path],inverse_exact:back===D[path].raw,operations:positioned});
}
const dc=o('owned_decoder/binding_contract.json'),rp=o('owned_decoder/role_projection.json'),sc=o('stdout_export_contract.json'),ic=o('original_intake_contract.json');
for(const [n,x]of [['decoder',dc],['projection',rp],['stdout',sc],['intake',ic]]){t('protocol:'+n,x.protocol===dc.protocol&&x.role_count===37);if(x.decoder)t('decoder_pin:'+n,x.decoder.sha256===F.rows['owned_decoder/decode_owned_original.js'].sha256);if(x.producer)t('producer_pin:'+n,x.producer.sha256===F.rows['print_retained_diagnostics.py'].sha256);}
t('role_order',eq(dc.roles,sc.roles)&&rp.roles.length===37);
for(const x of [dc,sc,ic])t('limits:'+x.schema,x.maximum_file_bytes===4194304&&x.maximum_total_bytes===16777216&&x.chunk_bytes===3072&&x.maximum_original_utf8_bytes===67108864);
t('decoder_actuals_unbound',[dc.actual_source_commit,dc.actual_run_id,dc.actual_job_id,dc.actual_attempt,dc.actual_provider_workspace,dc.actual_log_sha256].every(x=>x===null)&&dc.decoder_or_fixture_evaluated===false);
const old=D['owned_decoder/decode_owned_original.js'].raw,cur=P.programs['owned_decoder/decode_owned_original.js'],span=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i);return i>=0&&j>i?s.slice(i,j):null;};
for(const [n,a,b]of [['base64_helpers','  function encode(bytes)','  const ROOT='],['UTF8_gate','  const MAX_ORIGINAL_LOG_UTF8_BYTES','  const alphabet='],['header_helpers','  function sameObject','  let ']]){const x=span(old,a,b),y=span(cur,a,b);t('unchanged_'+n,x!==null&&x===y);}
t('unchanged_hash_helper',old.slice(0,old.indexOf('function decodeGuardedHorn'))===cur.slice(0,cur.indexOf('function decodeSavedTableResidue')));
t('decoder_entry',cur.includes('function '+dc.function_name+'('));
return {schema:'p196-residue-current-source-comparison-v1',status:q.every(x=>x.pass)?'PASS_CURRENT_SOURCE_METADATA_ONLY':'CURRENT_SOURCE_METADATA_FAILURE',total:q.length,passed:q.filter(x=>x.pass).length,failed:q.filter(x=>!x.pass).length,checks:q,derivations:ds,calls:{subject:0,compiler:0,kernel:0,decoder:0,producer:0,original:0,physical:0,old_validator:0},target_compile_status:'UNCOMPILED'};
}
