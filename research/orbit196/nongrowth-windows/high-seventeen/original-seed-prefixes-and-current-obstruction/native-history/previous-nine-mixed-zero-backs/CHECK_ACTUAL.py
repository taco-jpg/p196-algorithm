from pathlib import Path
import base64,datetime,hashlib,json,math,re,time,zlib
B=Path(__file__).resolve().parent
ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/current-m9-full17-native-365')
def ident(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def same(a,b):return all(a.get(k)==b.get(k) for k in ('bytes','sha256','git_blob'))
def dump(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
def dec(m):
 return zlib.decompress(base64.b64decode(m['body'],validate=True)) if m.get('encoding')=='zlib+base64' else m['body'].encode()
def jraw(b):return json.loads(b)
def inp(n):return (B/'inputs'/n).read_bytes()
def ck(g,n,v):rows.append(dict(group=g,label=n,pass_=bool(v)))
assert not (B/'CHECK_OUTPUT.json').exists(),'one independent comparison only'
started=time.monotonic();rows=[]
nb=inp('ROOT_NATIVE_COMPLETE.json');db=inp('ROOT_DATA_COMPLETE.json');N=jraw(nb);D=jraw(db)
K=jraw(D['members']['references/COMPLETE_DISABLED_INTAKE.json']['body'])
ck('root_custody','native carrier exact',ident(nb)==dict(bytes=428443,sha256='ca234bb33f359178297feba9a7011d7cfade1ceb9658ec97aa63d3b22ac4091b',git_blob='a6b3c303283f11180f1710c74a1e0b546f59dd7c'))
ck('root_custody','data carrier exact',ident(db)['git_blob']=='64b75894e7b3368206f673852203d2531ec246f3')
ck('root_custody','embedded intake exact',ident(D['members']['references/COMPLETE_DISABLED_INTAKE.json']['body'].encode())['git_blob']=='7576d8d0998846d2907fb6549e9b100e3980631a')
ck('root_custody','37 new and 69 inherited unique',len(N['members'])==N['member_count']==37 and len(N['inherited_originals'])==N['inherited_count']==69 and len({r['path'] for r in N['inherited_originals']})==69)
U={};capture={}
for name,m in N['members'].items():
 b=dec(m);local=(ROOT/name).read_bytes()
 ck('new_originals',name,ident(b)==m['identity'] and local==b)
 U[name]=b;capture[name]=dict(identity=ident(b),encoding=m['encoding'],body=m['body'])
for r in N['inherited_originals']:
 name=r['path'];q=r['recovery']
 if name=='COMPLETE_DATA_PREPARATION.json':b=db
 elif q['carrier']=='64b75894e7b3368206f673852203d2531ec246f3':b=dec(D['members'][q['member']])
 else:
  assert q['carrier']=='7576d8d0998846d2907fb6549e9b100e3980631a'
  b=dec(K['members'][q['member']])
 ck('inherited_custody',name,ident(b)==r['identity'] and (ROOT/name).read_bytes()==b and name not in U)
 U[name]=b
def j(n):return jraw(U[n])
R=j('NATIVE_RESULT.json');P=j('NATIVE_PLAN.json');I=j('INPUT.json');A=j('ACTIVATION.json');AP=j('ACTIVATION_PUBLICATION.json');Q=j('ROOT_MEASURED_GATE_RUN.json')
F=jraw(inp('OPERATIONAL_FOCUSED.json'));L=jraw(inp('LEASE_CYCLE210.json'));NR=jraw(inp('ROOT_NATIVE_RECEIPT.json'))
ck('review_reuse','201/17 control unchanged',F['checks']==201 and F['groups']==17 and same(F['INPUT'],ident(U['INPUT.json'])) and same(F['PLAN'],ident(U['NATIVE_PLAN.json'])))
ck('review_reuse','Root reused exact independent receipt',same(A['independent_receipt'],ident(inp('OPERATIONAL_RECEIPT.json'))) and A['independent_checks']==201 and A['independent_groups']==17)
ck('review_reuse','source/peer gates reused without execution',F['reused_reviews']==dict(intake='78/11',gate='95/11',source_author='161/12',source_peer='354/16'))
ck('root_custody','native receipt exact binding',ident(inp('ROOT_NATIVE_RECEIPT.json'))['git_blob']=='d545a589d79836c2f77bc34219465a0e3678dcf9' and NR['complete']==ident(nb) and NR['actual']==ident(U['NATIVE_RESULT.json']))
ck('root_custody','data receipt exact preserved',ident(inp('ROOT_DATA_RECEIPT.json'))['git_blob']=='c588b20025712dcfc52214ea6496cd33f95ee30e')
EP='P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks.growing_previous_nine_mixed_zero_backs_impossible'
MOD='P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks'
src=I['source'];aud=I['audit']
ck('full_api','exact source and audit bodies',src.encode()==U['sources/'+MOD.replace('.','/')+'.lean'] and aud.encode()==U['audit/ImportedAudit.lean'] and ident(src.encode())['git_blob']=='851afd1f45eb83a3a334ac9a015816b4e78236cc' and ident(aud.encode())['git_blob']=='07cd6adb2a5ab685869fa2793d8c59488cf74887')
sh=src.split('theorem growing_previous_nine_mixed_zero_backs_impossible',1)[1].split(':= by',1)[0]
ah=aud.split('\nexample',1)[1].split(':= by',1)[0]
args=['m','k','j','N','i','hm','hk','hj','hRoom','hMGrow','hKNG','hMK','hKJ','hPrevious','hLow','hBackPrevious','hBack']
ck('full_api','literal full public type',sh==ah and sh.strip().endswith(': False'))
ck('full_api','all17 ordered application arguments',aud.split('  exact '+EP,1)[1].split('#print',1)[0].split()==args and F['ordered_arguments']==args and I['arities']==P['primary_arities']==[17])
ck('full_api','all width modes/current joins retained',all(x in sh for x in ['Admissible N m','Admissible (N+1) k','Admissible (N+1) j','0<i ∧ i<N','carry m N=1','carry k (N+1)=0','nextColumns m N i=k i','nextColumns k (N+1) i=j i','m (i-1)=9','carry m i=1 ∧ carry k i=0','backCarry m N (i-1)=0','backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=0']))
ck('full_api','source0 audit1 reports',re.findall(r'(?m)^\s*#print axioms (\S+)',src)==[] and re.findall(r'(?m)^\s*#print axioms (\S+)',aud)==[EP] and I['compile_expected']==[] and I['expected']==[EP])
ck('full_api','exact project imports',re.findall(r'(?m)^import (\S+)',src)==['P196.Foundations.LychrelDigitSums'] and re.findall(r'(?m)^import (\S+)',aud)==[MOD])
ck('full_api','historical source comment retained', 'SOURCE_ONLY_UNCOMPILED' in src and 'no whole-map, forward guard, or ray induction is assumed' in src)
ck('context_scope','two nodes one edge three support',P['source_nodes']==2 and P['source_edges']==1 and len(P['support'])==3 and P['dependency_graph']=={MOD:['P196.Foundations.LychrelDigitSums'],'P196.Foundations.LychrelDigitSums':[]})
ck('context_scope','three exact runtime pins', [x['git_blob'] for x in P['runtime']]==['1d71eb1937c09bbb698499dfa83dc5cdd5900c7d','a7fa18115acdb60eb49cd24ca18c66b7f6222b4d','87db9c4cfbbb0066ea995b6143156d6e6254ad23'])
ck('context_scope','three exact support pins',[x['destination']['git_blob'] for x in P['support']]==['8a865176625283648a8a20dd2411ed77670eb0a2','63f80c5d3211e3835241337b7622593246519fb3','2b9c09be7e4e93f2ec15efe01ef1b66dab81e8b4'])
ck('context_scope','support identities match origins',all(same(x['origin'],x['destination']) for x in P['support']) and all(same(x['origin'],y['origin']) and same(x['destination'],y['destination']) for x,y in zip(P['support'],N['support_records'])))
ck('frozen_controls','unchanged a28 fff model',ident(U['RUN_NATIVE.py'])['git_blob']=='a28a0b5365e79083361ce994a3c343774ef012c9' and ident(U['CHECK_ACTUAL_MEASURED_GATE.py'])['git_blob']=='fff56b1cf062396c4e1036729034c640ef0ba4c2' and ident(U['PLAN_MODEL.py'])['git_blob']=='974efe4a4ba1c3663a360abe9e6c8c2052ab0b2c')
ck('frozen_controls','literal expected plan preserved',U['NATIVE_PLAN.json']==U['NATIVE_PLAN_EXPECTED.json'] and same(R['plan'],ident(U['NATIVE_PLAN.json'])) and same(R['runner'],ident(U['RUN_NATIVE.py'])))
ck('frozen_controls','original bounds unchanged',P['bounds']==dict(module_active_seconds=180,module_cleanup_seconds=5,replay_seconds=30,sampled_group_rss_bytes=3*1024**3,address_space_bytes=8*1024**3) and A['bounds']==P['bounds'])

ck('authority','live210 exact renewal body',same(A['current_renewal'],ident(inp('LEASE_CYCLE210.json'))) and L['errors']==[])
tasks=[x['response']['task'] for x in L['renewals'] if x['taskId']==A['task']['taskId']]
ck('authority','one genuine same-fence210 task',len(tasks)==1 and tasks[0]==A['task']==R['task']==N['task'] and A['task']['agentNumber']==365 and A['task']['owner']=='bowen' and A['task']['fence']==1 and A['task']['status']=='active')
ck('authority','old frozen PLAN expiry retained',P['task']==A['original_plan_lease_preserved'] and all(P['task'][k]==A['task'][k] for k in ['taskId','agentNumber','owner','fence']) and P['task']['expiresAt']<A['task']['expiresAt'])
ck('authority','published ACT exact original',A['authorized'] and same(R['activation'],ident(U['ACTIVATION.json'])) and AP['activation']==ident(U['ACTIVATION.json']) and AP['literal_readback'] and AP['native_calls_before_publication']==0)
ck('authority','complete prelaunch identities',same(A['root_prelaunch_review'],ident(U['ROOT_PRELAUNCH_REVIEW.json'])) and j('ROOT_PRELAUNCH_REVIEW.json')['status']=='PASS_READY_FOR_SEPARATE_ACT' and same(j('ROOT_PRELAUNCH_REVIEW.json')['inputs'],ident(U['ROOT_PRELAUNCH_INPUTS.json'])))
ck('authority','ACT binds frozen current inputs',A['plan_git_blob']==ident(U['NATIVE_PLAN.json'])['git_blob'] and A['runner_git_blob']==ident(U['RUN_NATIVE.py'])['git_blob'] and same(A['input'],ident(U['INPUT.json'])) and same(A['materialization'],ident(U['MATERIALIZATION_RECEIPT.json'])) and same(A['current_runtime'],ident(U['RUNTIME_VALIDATION.json'])) and same(A['scope_ledger'],ident(U['ROOT_SCOPE_LEDGER_BOUND.json'])))
ledger=j('ROOT_SCOPE_LEDGER_BOUND.json')
ck('history','bounded target prior0 only',ledger['bound_prior_attempts']==ledger['bound_active_seconds']==ledger['bound_cleanup_seconds']==A['prior_attempts']==P['prior_attempts']==0 and ledger['global_prior_absence_claim'] is False and 'UNKNOWN' in ledger['foreign_history'])
ck('history','no other scope or parent reset',ledger['unrelated_costs_unchanged'] and ledger['parent_costs_unchanged'] and not ledger['budget_reset'] and A['other_target_and_parent_costs_retained'] and not A['global_prior_absence_claim'])
ck('history','source checker failure history remains whole',len(K['members'])==33 and 'history/STORAGE_FAILURE.json' in K['members'] and dec(K['members']['history/CHECK_INTAKE.py.failed-empty'])==b'')
ck('history','no parent calls or closure',R['support_native_calls']==R['old_witness_native_calls']==R['source_and_audit_edits']==R['whole_branch_closures']==0 and R['P196']=='UNDECIDED' and N['admission'] is None)
ck('stages','exact one three-stage attempt',len(R['results'])==R['native_calls']==N['native_calls']==3 and [x['kind'] for x in R['results']]==['compile','official_default_replay','full_imported_audit'] and sorted(p.name for p in (ROOT/'attempts').iterdir() if p.is_dir())==['01','02','03'])
pa=0.0;pc=0.0
base_context=[]
for x in P['support']:
 base_context.extend([dict(role='support_origin',identity=x['origin']),dict(role='support_destination',identity=x['destination'])])
base_context.extend(dict(role='runtime',identity={k:v for k,v in x.items() if k!='role'}) for x in P['runtime'])
base_context.extend([dict(role='source',identity=P['source']),dict(role='audit',identity=P['audit'])])
pubtime=datetime.datetime.strptime(AP['captured_utc'],'%Y-%m-%d %H:%M:%S UTC').replace(tzinfo=datetime.timezone.utc).timestamp()
stage_summaries=[]
fields=['exit_code','limit_reason','exception','active_seconds','cumulative_active_seconds','cleanup_seconds','cumulative_cleanup_seconds','cpu_seconds','sampled_peak_group_rss_bytes','sampled_peak_group_virtual_bytes','rss_sample_count','rusage_maxrss_kib','kill_sent','cleanup_error','remaining_group_members','remaining_live_group_members','group_vacancy_checked']
for ix,r in enumerate(R['results']):
 i=r['id'];d='attempts/'+i+'/';pre=j(d+'PRELAUNCH.json');st=j(d+'STARTED.json');po=j(d+'PROCESS_OUTCOME.json');ca=j(d+'CONTEXT_AFTER.json')
 ck('stage_originals',i+' complete result',j(d+'RESULT.json')==r)
 ck('stage_originals',i+' complete outcome',all(po[k]==r[k] for k in fields))
 ck('stage_originals',i+' PRELAUNCH and STARTED bindings',pre['job']==P['jobs'][ix] and pre['task']==A['task'] and same(pre['plan'],R['plan']) and same(pre['activation'],R['activation']) and same(st['prelaunch'],ident(U[d+'PRELAUNCH.json'])))
 ck('stage_commands',i+' exact job and environment',all(r[k]==P['jobs'][ix][k] for k in ['id','kind','input','outputs','argv']) and r['cwd']==P['cwd'] and r['environment']==P['environment'])
 ck('stage_terminal',i+' success status',r['status']=='PASS' and r['exit_code']==0 and r['limit_reason'] is None and r['exception'] is None and r['cleanup_error'] is None and not r['kill_sent'])
 ck('stage_terminal',i+' group vacancy',r['remaining_group_members']==r['remaining_live_group_members']==[] and r['group_vacancy_checked'] is True)
 for key in ['active_seconds','cleanup_seconds','cpu_seconds']:
  ck('resources',i+' finite '+key,isinstance(r[key],(float,int)) and not isinstance(r[key],bool) and math.isfinite(r[key]) and r[key]>=0)
 ck('resources',i+' sampled group bounds',0<r['sampled_peak_group_rss_bytes']<=3*1024**3 and 0<r['sampled_peak_group_virtual_bytes']<=8*1024**3 and r['rss_sample_count']>0)
 ck('accounting',i+' prior spent unchanged',pre['spent_before']==pa and pre['cleanup_before']==pc)
 pa+=r['active_seconds'];pc+=r['cleanup_seconds']
 ck('accounting',i+' exact cumulative',r['cumulative_active_seconds']==pa and r['cumulative_cleanup_seconds']==pc and pa<=180 and pc<=5)
 for stream in ['stdout','stderr']:
  ck('streams',i+' '+stream,U[d+stream].decode()==r[stream] and same(r[stream+'_identity'],ident(U[d+stream])))
 ck('streams',i+' empty stderr',U[d+'stderr']==b'')
 expected=[] if ix<2 else [EP]
 ck('axioms',i+' exact report list',r['expected_endpoints']==expected and [q[0] for q in r['axiom_reports']]==expected)
 reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",r['stdout'],flags=re.S)
 ck('axioms',i+' parse literal stream', [list(q) for q in reports]==r['axiom_reports'] and set(r['observed_axioms'])<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in r['stdout'] and 'error:' not in r['stdout'])
 context=base_context+([] if ix==0 else [dict(role='retained_product',identity=q) for q in R['results'][0]['output_products']])
 ck('context_snapshots',i+' exact before and after',pre['context']==ca['records']==context and ca['error'] is None and same(r['context_after'],ident(U[d+'CONTEXT_AFTER.json'])))
 ts=datetime.datetime.fromisoformat(st['wall_start_utc']).timestamp()
 ck('authority',i+' publication and live lease at run',pubtime<ts and A['task']['updatedAt']/1000<=ts and (ts+r['active_seconds']+r['cleanup_seconds'])*1000<A['task']['expiresAt'] and st['pid']==st['pgid'] and st['pid']>0)
 ck('input_binding',i+' exact input',pre['input']==r['input_identity'] and same(r['input_identity'],ident(U[str(Path(r['input']).relative_to(ROOT))])))
 if ix!=1:ck('stage_commands',i+' strict flags',r['argv'][1:5]==['-j1','-DautoImplicit=false','-DwarningAsError=true','-DElab.async=false'])
 else:ck('same_object_replay','default exact object',r['argv']==[P['runtime'][1]['path'],MOD] and r['input_identity']==R['results'][0]['output_products'][0] and r['outputs']==r['output_products']==[] and r['active_seconds']<=30)
 stage_summaries.append(dict(id=i,kind=r['kind'],active=r['active_seconds'],cleanup=r['cleanup_seconds'],peak_rss=r['sampled_peak_group_rss_bytes'],peak_virtual=r['sampled_peak_group_virtual_bytes'],axioms=r['observed_axioms'],start=st['wall_start_utc']))
ck('accounting','whole exact totals',pa==R['active_seconds']==R['cumulative_scope_active_seconds']==N['active_seconds']==4.254581948000123 and pc==R['cleanup_seconds']==R['cumulative_scope_cleanup_seconds']==N['cleanup_seconds']==0.0021724050093325786)
ck('accounting','target initial debit0',R['charged_active_before']==R['charged_cleanup_before']==P['charged_active_before']==P['charged_cleanup_before']==A['charged_active_before']==A['charged_cleanup_before']==0)

products=R['results'][0]['output_products']+R['results'][2]['output_products']
ck('fresh_products','exact four products and aggregate',R['retained_products']==products and len(products)==N['fresh_product_count']==4 and sum(x['bytes'] for x in products)==N['fresh_product_bytes']==625991)
product_manifest=[]
for rec in products:
 name=str(Path(rec['path']).relative_to(ROOT));m=N['members'][name];b=U[name]
 ck('fresh_products',name,same(rec,ident(b)) and m['encoding']=='zlib+base64' and base64.b64encode(zlib.compress(b,9)).decode()==m['body'])
 q=B/'fresh_products'/name
 assert not q.exists();q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 product_manifest.append(dict(original_path=rec['path'],review_copy=str(q),identity=ident(b),raw_bytes_present=True,carrier_member=name,standalone_remote_binary_publication=False))
ck('measured_gate','exact published result and gate',ident(U['NATIVE_RESULT.json'])==N['actual']==NR['actual'] and ident(U['ROOT_MEASURED_GATE_RUN.json'])==N['gate']==NR['measured_gate'])
ck('measured_gate','one unchanged actual after gate',Q['exit_code']==0 and Q['actual_before']==Q['actual_after']==ident(U['NATIVE_RESULT.json']) and Q['actual_unchanged'] and Q['checker_native_calls']==Q['native_reruns']==0 and N['gate_invocations']==1)
ck('measured_gate','exact fff gate and recorder bodies',same(Q['gate'],ident(U['CHECK_ACTUAL_MEASURED_GATE.py'])) and same(Q['recorder'],ident(inp('run_measured_gate_once.py'))))
ck('measured_gate','argv only selected gate and actual',Q['argv'][1:]==[str(ROOT/'CHECK_ACTUAL_MEASURED_GATE.py'),str(ROOT/'NATIVE_RESULT.json')])
gs=j('ROOT_MEASURED_GATE.stdout.txt')
ck('measured_gate','exact original streams',same(Q['stdout'],ident(U['ROOT_MEASURED_GATE.stdout.txt'])) and same(Q['stderr'],ident(U['ROOT_MEASURED_GATE.stderr.txt'])) and U['ROOT_MEASURED_GATE.stderr.txt']==b'')
ck('measured_gate','recorded gate agrees with totals',gs['status']=='PASS_MEASURED_30_180_5_ONLY' and gs['native_calls_by_checker']==0 and gs['replay_seconds']==R['results'][1]['active_seconds'] and gs['aggregate_active']==pa and gs['aggregate_cleanup']==pc and gs['independent_actual_review_still_required'])
gt=datetime.datetime.fromisoformat(Q['captured_utc']).timestamp()
last=datetime.datetime.fromisoformat(j('attempts/03/STARTED.json')['wall_start_utc']).timestamp()
ck('measured_gate','recorded after final process',gt>last+R['results'][2]['active_seconds']+R['results'][2]['cleanup_seconds'])
ck('actual_scope','all three PASS source0 audit1',R['status']=='PASS' and R['results'][0]['axiom_reports']==[] and set(R['results'][2]['observed_axioms'])=={'propext','Classical.choice','Quot.sound'})
ck('actual_scope','no extra proof process authorization',A['parent_native_authorization'] is False and A['source_and_audit_edits']==0 and A['stage_count']==3 and A['compile_expected']==[] and A['audit_expected']==[EP])
ck('actual_scope','runner retained fresh vacancy assertions',"for p in job['outputs']:assert not Path(p).exists()" in U['RUN_NATIVE.py'].decode() and "assert not (B/'attempts').exists(),'No implicit retry'" in U['RUN_NATIVE.py'].decode())
ck('actual_scope','original native closure unclaimed',N['whole_branch_closures']==0 and N['P196']=='UNDECIDED' and R['whole_branch_closures']==0 and R['P196']=='UNDECIDED')
capture_report=dict(schema='independent295-m9-actual-original-custody-v1',new_originals={n:ident(b) for n,b in U.items() if n in N['members']},inherited_originals={n:ident(b) for n,b in U.items() if n not in N['members']},all_local_originals_match=all(r['pass_'] for r in rows if r['group'] in ['new_originals','inherited_custody']),product_records=product_manifest,parent_runtime_binary_reads=0,source_object_origin='Fresh target products independently decoded, locally read, hashed and copied; accepted support/runtime hashes consumed from exact recorded metadata only.')
(B/'CAPTURE_MANIFEST.json').write_bytes(dump(capture_report))
(B/'FULL_PUBLIC_TYPE.txt').write_text('theorem growing_previous_nine_mixed_zero_backs_impossible'+sh+'\n')
fail=[r for r in rows if not r['pass_']]
out=dict(schema='independent295-m9-full17-actual-check-v1',status='PASS_ACTUAL_FULL17_CUSTODY_PENDING_ROOT_ADMISSION' if not fail else 'FAIL',checks=len(rows),groups=len({r['group'] for r in rows}),failures=fail,results=rows,stages=stage_summaries,actual=ident(U['NATIVE_RESULT.json']),gate=ident(U['ROOT_MEASURED_GATE_RUN.json']),native_carrier=ident(nb),data_carrier=ident(db),new_originals=37,inherited_originals=69,fresh_products=product_manifest,full_arity=17,ordered_arguments=args,compile_query_count=0,audit_query_count=1,active_seconds=pa,cleanup_seconds=pc,current_task=A['task'],original_plan_task=P['task'],review_activity=dict(new_comparisons=1,native_calls=0,gate_calls=0,controller_calls=0,model_calls=0,source_peer_suite_reruns=0,operational_suite_reruns=0,census_calls=0,parent_runtime_binary_reads=0),source_review_reused=dict(author='161/12',peer='354/16',intake='78/11',operational='201/17',gate='95/11'),scope='Current-only conditional M-to-K-to-J obstruction. No actual original196 occurrence, whole-map, forward guard, ray induction or global closure added.',admission=None)
(B/'CHECK_OUTPUT.json').write_bytes(dump(out))
execution=dict(schema='independent295-data-only-actual-review-execution-v1',argv=['python',str(Path(__file__).resolve())],data_elapsed_seconds=time.monotonic()-started,checker=ident(Path(__file__).read_bytes()),output=ident((B/'CHECK_OUTPUT.json').read_bytes()),native_calls=0,gate_calls=0,old_comparisons=0,status=out['status'])
(B/'CHECK_EXECUTION.json').write_bytes(dump(execution))
print(json.dumps({k:out[k] for k in ['status','checks','groups','failures','active_seconds','cleanup_seconds']},indent=2))
raise SystemExit(0 if not fail else 1)

