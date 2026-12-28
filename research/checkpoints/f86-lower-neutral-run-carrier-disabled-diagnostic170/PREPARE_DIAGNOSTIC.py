from pathlib import Path
import ast,hashlib,json,os,shutil
R=Path(__file__).resolve().parent;P=R/'packet'
N=Path('/workspace/scratch/uniform-lower-carrier-first-exit-native-preparation-0001')
OLD=Path('/workspace/scratch/uniform-lower-nine-diagnostic-recovery-0003/RUN_DIAGNOSTIC.py')
FAILED=Path('/workspace/scratch/uniform-lower-neutral-run-carrier-timeout170')
def pin(p):
 b=Path(p).read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(name,value):
 p=R/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2)+'\n')
def cp(src,name):
 p=R/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,p);assert p.read_bytes()==Path(src).read_bytes()
report=json.loads((N/'LEAN_VERIFICATION.json').read_text());assert report['status']=='FAILED' and len(report['stages'])==1
inputs=json.loads((N/'INPUT_BINDINGS.json').read_text());original=json.loads((N/'INPUT_BINDINGS.json').read_text())
links=[]
for x in inputs['objects']:
 old=Path(x['path']);new=R/'objects'/x['relative_path'];new.parent.mkdir(parents=True,exist_ok=True)
 assert not new.exists();os.link(old,new)
 assert (new.stat().st_dev,new.stat().st_ino)==(old.stat().st_dev,old.stat().st_ino)
 assert new.stat().st_size==x['binding']['bytes'] and new.stat().st_mode&0o777==x['permissions']
 x['restoration_source']=str(old);x['path']=str(new)
 links.append(dict(module=x['module'],source=str(old),path=str(new),binding=x['binding'],same_device_inode=True))
sources={}
for oldkey,newkey in [('carrier_source','canonical'),('carrier_audit','carrier_audit'),('consumer_source','consumer_source'),('consumer_audit','consumer_audit')]:
 x=original['sources'][oldkey];name='reference/'+x['relative_path'];cp(x['path'],name)
 sources[newkey]={**x,'path':str(R/name),'relative_path':name}
sources['instrumented']={'path':str(R/'source/ExistingNeutralBandRunSupplier.lean'),'relative_path':'source/ExistingNeutralBandRunSupplier.lean','binding':pin(R/'source/ExistingNeutralBandRunSupplier.lean'),'permissions':420,'marker_only':True}
inputs['sources']=sources;inputs['historical_two_targets']=inputs.pop('targets');inputs['current_target']='ExistingNeutralBandRunSupplier diagnostic only'
inputs['search_path']['LEAN_PATH']=str(R/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean'
inputs['status']='DISABLED_SINGLE_CARRIER_MARKER_DIAGNOSTIC'
inputs['diagnostic_source_only']=True;put('INPUT_BINDINGS.json',inputs)
put('INPUT_RESTORATION.json',dict(schema=1,objects=links,exact62_hardlinks=True,runtime_rows_reused_verbatim=inputs['runtime_and_standard']==original['runtime_and_standard'],current_streaming_content_rehashes=0,qualification='Every physical file is the exact same inode as the closed41603 checked input. Future authorized runner checks all bytes/modes before and after its one process.'))
h=json.loads((N/'PRIOR_ATTEMPT_HISTORY.json').read_text())
h['scope']='Lower carry ports; single carrier import/declaration localization'
h['prior_native_attempts']+=1;h['prior_full_history_lower_bound_seconds']=report['full_history_cost_lower_bound_seconds'];h['prior_comparable_native_seconds']=report['comparable_native_history_seconds']
h['last_failed_carrier']={'commit':'761f29073f504a42be8048df406016441840c124','readback':'fa17c810fe6600c027de9052ae386929e4becf5d','session':41603,'report_binding':pin(N/'LEAN_VERIFICATION.json'),'stage':report['stages'][0],'full_wrapper_seconds':report['current_full_wrapper_seconds'],'cause':'UNESTABLISHED','no_object':True,'later_stages_started':0}
put('PRIOR_ATTEMPT_HISTORY.json',h)
cp(N/'PRELAUNCH_AUTHORITY.json','reference/CLOSED_FIRST_ATTEMPT_AUTHORITY.json')
put('CURRENT_NATIVE_CLAIM.json',{'task':json.loads((N/'PRELAUNCH_AUTHORITY.json').read_text())['task'],'scope':'Historical issuance snapshot; no diagnostic authority inferred.'})
cp(N/'LEAN_VERIFICATION.json','reference/CLOSED_FIRST_ATTEMPT_REPORT.json')
cp(FAILED/'PUBLICATION_COMPLETE.json','reference/CLOSED_FAILURE_PUBLICATION.json')
cp(FAILED/'EXEC_RECEIPTS.json','reference/CLOSED_EXEC_RECEIPTS.json')
cp(OLD,'reference/BASELINE_RUN_DIAGNOSTIC.py')
text=OLD.read_text();baseline=text;operations=[]
def replace(old,new,label):
 global text
 count=text.count(old);assert count>0,(label,count)
 text=text.replace(old,new);operations.append({'label':label,'count':count,'old':old,'new':new})
start=text.index('root=Path(__file__)');end=text.index('def stamp():')
paths=['RUN_DIAGNOSTIC.py','INPUT_BINDINGS.json','MARKER_STRIPPING_INVERSE.json','PRIOR_ATTEMPT_HISTORY.json','CURRENT_PREPARATION_SCOPE.json','CURRENT_NATIVE_CLAIM.json','source/ExistingNeutralBandRunSupplier.lean','reference/ExistingNeutralBandRunSupplier.lean','reference/ExistingNeutralBandRunSupplierAudit.lean','reference/LowerFirstExitCarryPorts.lean','reference/LowerFirstExitCarryPortsAudit.lean','reference/CLOSED_FIRST_ATTEMPT_REPORT.json','reference/CLOSED_FAILURE_PUBLICATION.json','reference/CLOSED_EXEC_RECEIPTS.json']
setup="""root=Path(__file__).resolve().parent
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=runtime/'lean4/bin/lean'
source=root/'source/ExistingNeutralBandRunSupplier.lean'
canonical=root/'reference/ExistingNeutralBandRunSupplier.lean'
output=root/'diagnostic_object/ExistingNeutralBandRunSupplier.olean'
marker_file=source.parent/'CARRIER_DIAGNOSTIC_PROGRESS_170.txt'
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0}
task_id='p196-f86-lower-nine-first-matched-exit-carry-ports'
source_commit='af6ce8dbc8074e0455e6579456b75ba4029dfbc5'
source_root='research/checkpoints/f86-existing-neutral-run-import-adaptation-source'
source_readback='67f41d82eca3c8cc84359d85ed5b0e07ba58e03b'
"""+'expected_execution_paths={'+','.join(repr(x) for x in sorted(paths))+"}\nqueries=['PaperBandBudgets.band_mirror','PaperBandBudgets.band_carry','PaperBandBudgets.nine_run_no_overflow']\n"
replace(text[start:end],setup,'current exact source/task/path/query interfaces')
replace("len(inputs['objects'])==59","len(inputs['objects'])==62",'exact62 input count')
replace("len(inverse['markers'])==16","len(inverse['markers'])==28",'28 exact markers')
replace("{'objects':59,'standard':1471,'runtime':5,'source_files':3","{'objects':62,'standard':1471,'runtime':5,'source_files':5",'current input receipt counts')
replace("['fence']==3","['fence']==1",'current lower task fence1')
replace('d476126b2e60caa75fcb72bc019773631724adf5aa5e8a4129ace56414144245','c7368a1eb59681f2f41cb562be25883694c499a88b4e851b2e3e7eccd348e2ce','canonical carrier source pin')
replace('d2b242c128764ad1fd155b5b489530c7bf83e9d709b907fece2e570bb0445db0','484649fd2fb123fb0d5b9632378e23d621b7eaf5bc3d625dbe38c8f274676fd3','marked carrier source pin')
replace("""assert history['scope']=='UpperTenLowerNineSuccessor only'
prior=Decimal(history['prior_native_stage_seconds'])
assert prior==Decimal('60.03289868399588')
assert history['prior_full_wrapper_cost']=='UNKNOWN' and history['original153_ledger_is_separate'] is True
assert authority['prior_native_stage_seconds']==str(prior)
assert authority['historical_cost_scope']==history['prior_elapsed_scope']
""","""assert history['scope']=='Lower carry ports; single carrier import/declaration localization'
prior=Decimal(history['prior_full_history_lower_bound_seconds'])
prior_native=Decimal(history['prior_comparable_native_seconds'])
assert prior==Decimal('447.78576110099588')
assert prior_native==Decimal('295.73671175799588')
assert history['historical_first_wrapper_overhead']=='UNKNOWN'
assert history['original153_ledger_is_separate'] is True and history['cost_reset'] is False
assert authority['prior_full_history_lower_bound_seconds']==str(prior)
assert authority['prior_comparable_native_seconds']==str(prior_native)
assert authority['last_failed_carrier_commit']==history['last_failed_carrier']['commit']
assert authority['last_failed_carrier_readback']==history['last_failed_carrier']['readback']
assert history['last_failed_carrier']['report_binding']==pin(root/'reference/CLOSED_FIRST_ATTEMPT_REPORT.json')
""",'preserved two-ledger current lower history and exact failed attempt')
replace(""" 'prior_native_stage_seconds':str(prior),'historical_cost_scope':history['prior_elapsed_scope'],
 'historical_full_wrapper_cost':'UNKNOWN','original153_ledger_is_separate':True,
""",""" 'prior_full_history_lower_bound_seconds':str(prior),'prior_comparable_native_seconds':str(prior_native),
 'historical_first_wrapper_overhead':'UNKNOWN','original153_ledger_is_separate':True,
""",'truthful current report history field names')
replace("observed['index']==15","observed['index']==27",'complete28-marker endpoint')
replace("str(prior+native)","str(prior_native+native)",'separate comparable-native accumulation')
replace("Historical preflight/postflight costs remain UNKNOWN; the comparable native-stage sum and current full-wrapper charge are separate.","The earliest historical wrapper overhead remains UNKNOWN; every recorded later full-wrapper charge is retained, and the comparable native sum is tracked separately.",'exact remaining historical qualification')
recovered=text
for op in reversed(operations):
 assert recovered.count(op['new'])==op['count'],op['label']
 recovered=recovered.replace(op['new'],op['old'])
assert recovered==baseline
ast.parse(text)
(R/'RUN_DIAGNOSTIC.py').write_text(text)
put('RUNNER_EXACT_DELTA.json',{'schema':1,'baseline_path':str(OLD),'baseline':pin(OLD),'current':pin(R/'RUN_DIAGNOSTIC.py'),'operations':operations,'whole_inverse_exact':True,'runner_executed':False})
scope={'schema':1,'status':'DISABLED_SINGLE_CARRIER_COMPILE_DIAGNOSTIC',
 'task_id':'p196-f86-lower-nine-first-matched-exit-carry-ports','agent':468,'fence':1,
 'task_snapshot_qualification':'The saved issuance is historical. Root must supply a fresh unexpired grant after reviewing this exact disabled preparation.',
 'source_commit':inputs['source_commit'],'source_root':inputs['source_root'],'source_readback':inputs['source_readback'],
 'canonical_source':pin(R/'reference/ExistingNeutralBandRunSupplier.lean'),
 'effective_source':pin(R/'source/ExistingNeutralBandRunSupplier.lean'),
 'source_change':'28 deterministic file-marker insertions only; complete byte-exact stripping inverse; all13 original declarations and3 queries retained.',
 'proposed_native_processes':1,'native_enabled':False,'actual_native_processes':0,
 'replay_executions':0,'audit_executions':0,'accepted_parent_reruns':0,'diagnostic_object_admission':False,
 'downstream_launches':0,'limits':{'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0},
 'prior_full_history_lower_bound_seconds':'447.78576110099588','prior_comparable_native_seconds':'295.73671175799588',
 'historical_first_wrapper_overhead':'UNKNOWN','cost_reset':False,
 'closed_failure':{'commit':'761f29073f504a42be8048df406016441840c124','readback':'fa17c810fe6600c027de9052ae386929e4becf5d','session':41603},
 'failure_cause':'UNESTABLISHED','source_defect_established':False,
 'marker_interpretation':'Only the last completed marker command and the following source boundary are observed; this does not by itself prove a source defect or failure cause.',
 'host_snapshot_scope':'One read-only post-failure observation, not retrospective pressure or contention evidence.',
 'runtime_scope':{'project_objects':62,'standard_objects':1471,'runtime_components':5,'source_files':5,'whole5145_runtime_equivalence_claimed':False},
 'authority_state':'ABSENT','root_review_state':'PENDING','original153_ledger_is_separate':True,'P196':'UNDECIDED'}
put('CURRENT_PREPARATION_SCOPE.json',scope)
pinset={'schema':1,'scope':'Exact disabled one-process carrier diagnostic control files','files':{n:pin(R/n) for n in sorted(paths)}}
put('EXECUTION_PINSET.json',pinset)
template={'schema':1,'status':'DISABLED_TEMPLATE_NOT_AUTHORITY','native_enabled':False,'agent':468,'fence':1,
 'task':None,'kind':'compile-diagnostic-only','new_processes_allowed':1,'limits':scope['limits'],
 'source_commit':inputs['source_commit'],'source_root':inputs['source_root'],'source_readback':inputs['source_readback'],
 'effective_source':scope['effective_source'],'approved_preparation_commit':None,'execution_pinset':pin(R/'EXECUTION_PINSET.json'),
 'review':{'complete_current_controls':False,'artifact_kind':None,'commit':None,'binding':None},
 'prior_full_history_lower_bound_seconds':scope['prior_full_history_lower_bound_seconds'],
 'prior_comparable_native_seconds':scope['prior_comparable_native_seconds'],
 'last_failed_carrier_commit':scope['closed_failure']['commit'],'last_failed_carrier_readback':scope['closed_failure']['readback'],
 'binding_rule':'The grant binds an already-existing disabled-preparation commit; the separate post-publication descriptor names the later enabled commit. No Git self-reference.'}
put('AUTHORIZATION.template.json',template)
records=[]
def check(name,condition,observed=None):
 records.append({'name':name,'pass':bool(condition),'observed':observed})
 assert condition,name
check('whole_runner_inverse',recovered==baseline,{'operations':len(operations)})
check('runner_parses',isinstance(ast.parse(text),ast.Module))
check('one_process_launch_site',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen' for n in ast.walk(ast.parse(text)))==1)
check('runtime_rows_exact',inputs['runtime_and_standard']==original['runtime_and_standard'])
check('accepted62_order_and_binding',[(x['module'],x['relative_path'],x['binding'],x['permissions']) for x in inputs['objects']]==[(x['module'],x['relative_path'],x['binding'],x['permissions']) for x in original['objects']])
check('same_inode62',len(links)==62 and all(x['same_device_inode'] for x in links))
check('source_only_marker_inverse',json.loads((R/'MARKER_STRIPPING_INVERSE.json').read_text())['whole_inverse_exact'] is True)
inv=json.loads((R/'MARKER_STRIPPING_INVERSE.json').read_text()); stripped=(R/'source/ExistingNeutralBandRunSupplier.lean').read_text()
for m in inv['markers']:
 check('unique_marker_'+str(m['index']),stripped.count(m['text'])==1)
 stripped=stripped.replace(m['text'],'',1)
check('actual_complete_stripping',stripped.encode()==(R/'reference/ExistingNeutralBandRunSupplier.lean').read_bytes())
decl=json.loads((R/'reference/EXACT_DECLARATION_EXTRACTION.json').read_text())['declarations']
check('all13_verbatim_declarations',len(decl)==13 and all(stripped.count(v['declaration'])==1 for v in decl.values()))
check('all3_axiom_queries',stripped.count('#print axioms ')==3 and inv['original_queries_preserved'] in stripped)
check('sources_pin_exact',all(pin(v['path'])==v['binding'] for v in inputs['sources'].values()))
check('scope_disabled',scope['native_enabled'] is False and template['native_enabled'] is False and template['task'] is None)
check('same_resource_limits',scope['limits']==json.loads((N/'PRELAUNCH_AUTHORITY.json').read_text())['limits'])
check('closed_single_failure',report['status']=='FAILED' and len(report['stages'])==1 and report['stages'][0]['timed_out'] is True and report['stages'][0]['object'] is None)
check('full_history447_preserved',h['prior_full_history_lower_bound_seconds']=='447.78576110099588')
check('native_history295_preserved',h['prior_comparable_native_seconds']=='295.73671175799588')
check('original153_untouched',h['original153_separate_ledger']==json.loads((N/'PRIOR_ATTEMPT_HISTORY.json').read_text())['original153_separate_ledger'])
check('historical_unknown_preserved',h['historical_first_wrapper_overhead']=='UNKNOWN' and h['cost_reset'] is False)
check('complete_pinset',set(pinset['files'])==set(paths) and all(pin(R/n)==b for n,b in pinset['files'].items()))
check('acyclic_authority_gate',"authority['approved_preparation_commit']!=publication['commit']" in text and "'prelaunch_commit':publication['commit']" in text)
check('streaming_hashing_unchanged',text[text.index('def pin(p):'):text.index('def load(name):')]==baseline[baseline.index('def pin(p):'):baseline.index('def load(name):')])
check('cleanup_unchanged',text[text.index('def cleanup(kind):'):text.index('try:\n save()')]==baseline[baseline.index('def cleanup(kind):'):baseline.index('try:\n save()')])
check('single_launch_engine_unchanged',text[text.index('try:\n save()'):text.index(' if code==0 and not timed_out:')]==baseline[baseline.index('try:\n save()'):baseline.index(' if code==0 and not timed_out:')])
check('cause_unestablished',scope['failure_cause']=='UNESTABLISHED')
for n in ['ROOT_DIAGNOSTIC_AUTHORIZATION.json','PRELAUNCH_PUBLICATION.json','DIAGNOSTIC_RESULT.json','ACTIVATION_CONSUMED.json','compile.log','compile.resource.json','diagnostic_object/ExistingNeutralBandRunSupplier.olean','source/CARRIER_DIAGNOSTIC_PROGRESS_170.txt']:
 check('absent_'+n,not (R/n).exists())
put('CURRENT_PREPARATION_DATA.json',{'schema':1,'status':'PASS_DISABLED_CURRENT_PREPARATION_DATA','checks':records,'passed':len(records),'failed':0,'runner_executions':0,'native_calls':0,'old_suites_rerun':0})
(R/'README.md').write_text('''# Disabled carrier marker diagnostic

The first carrier compile stopped at its 60-second wall limit. Its empty log does not establish a source defect. This preparation preserves that complete attempt, all recorded costs, the exact 62 accepted inputs, 1,471 standard objects, five runtime files, original source, both pending literal audits, and unchanged consumer source.

The proposed single compile inserts 28 file markers around the import, 13 existing declarations, and the three original axiom queries. Removing those insertions recovers the canonical 4,625-byte source exactly. No mathematical declaration is changed. Any generated diagnostic object is unadmitted.

The historical lower full-cost lower bound is 447.78576110099588 seconds; comparable native time is 295.73671175799588 seconds. Earliest historical wrapper overhead remains unknown. The original153 ledger is separate and unchanged. Current native calls, replay, audit, and downstream launches are all zero.

Root must review the exact disabled controls, supply a fresh unexpired authority, then publish and completely read back its acyclic enabled prelaunch before a single bounded execution. The template is not authority. No original-provider request, branch action, or baseline compiler invocation is part of this preparation.
''')
names=sorted([str(p.relative_to(R)) for p in R.rglob('*') if p.is_file() and not p.is_relative_to(P) and not p.is_relative_to(R/'objects') and p.name!='PUBLICATION_BUNDLE.json'])
for name in names: cp(R/name,'packet/'+name)
files={name:(P/name).read_text() for name in names}
rows=[{'path':name,**pin(P/name)} for name in names]
put('PUBLICATION_BUNDLE.json',{'files':files,'rows':rows})
print(json.dumps({'status':'PASS_DISABLED','files':len(files),'checks':len(records),'operations':len(operations),'runner':pin(R/'RUN_DIAGNOSTIC.py'),'inputs':pin(R/'INPUT_BINDINGS.json'),'native_calls':0},sort_keys=True))
