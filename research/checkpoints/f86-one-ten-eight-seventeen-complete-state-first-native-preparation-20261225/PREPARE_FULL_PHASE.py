from pathlib import Path
from decimal import Decimal
import copy, errno, hashlib, json, os, re, shutil
root=Path(__file__).resolve().parent
packet=root/'packet'
future=Path('/workspace/scratch/audit-return40-future-ports51-alias-retry-0001')
core=Path('/workspace/scratch/audit-one-ten-eight-seventeen-phase-first-native-0001')
source_root=Path('/workspace/scratch/audit-one-ten-eight-seventeen-full-phase-source-0001')
review_root=Path('/workspace/scratch/root468-full-phase-source-review172')
registry_root=Path('/workspace/scratch/root468-original-two-checked-exit-successors-full153')
prior=Decimal('1019.6252141409926')
source_commit='6c12cbae7138e0434ba8197b22748ea3a3ccd283'
source_readback='d8d50bff2b7ec08183635fa16fc60de1240e59cb'
source_packet_root='research/checkpoints/f86-one-ten-eight-seventeen-complete-state-first-exit-source-20261225'
pin_fields=['bytes','sha256','git_blob_sha1','mode']
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+bytes([0]))
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def binding(x):return {k:x[k] for k in pin_fields}
def read(p):return json.loads(Path(p).read_text())
def put(p,x):
 p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+chr(10))
def link(src,dst):
 src=Path(src);dst=Path(dst);dst.parent.mkdir(parents=True,exist_ok=True)
 assert not dst.exists(),str(dst)
 try:os.link(src,dst);method='hardlink'
 except OSError as e:
  if e.errno!=errno.EXDEV:raise
  shutil.copyfile(src,dst);os.chmod(dst,src.stat().st_mode&0o777);method='EXDEV_exact_copy'
 return method
assert not (root/'PREPARATION_DATA.json').exists()
assert not (root/'PREPARATION_ATTEMPT.json').exists()
put(root/'PREPARATION_ATTEMPT.json',{'schema':1,'status':'STARTED_DATA_ONLY','native_processes':0,'historical_suites_executed':0})
packet.mkdir(exist_ok=False)
records=[];aliases=[]
def check(name,ok,**extra):
 row={'name':name,'pass':bool(ok),**extra};records.append(row)
 assert ok,row
def alias(src,dst_rel,expected=None,origin=None):
 src=Path(src);actual=pin(src)
 if expected is not None:check('whole_input_binding:'+dst_rel,actual==expected,path=str(src))
 method=link(src,packet/dst_rel)
 check('whole_packet_body:'+dst_rel,pin(packet/dst_rel)==actual)
 aliases.append({'path':dst_rel,'binding':actual,'source_path':str(src),'method':method,'origin':origin})
 return actual
fdesc=read(future/'CHECKED_PUBLICATION_COMPLETE.json')
cdesc=read(core/'CHECKED_PUBLICATION_COMPLETE.json')
sdesc=read(source_root/'PUBLICATION_COMPLETE.json')
rdesc=read(review_root/'PUBLICATION_COMPLETE.json')
finput=read(future/'INPUT_BINDINGS.json');cinput=read(core/'INPUT_BINDINGS.json')
frun=read(future/'LEAN_VERIFICATION.json');crun=read(core/'LEAN_VERIFICATION.json')
registry=read(registry_root/'EXTRA_CHECKED_OBJECTS.json')
check('future_checked_six_stages',frun['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(frun['stages'])==6 and frun['native_processes_started']==6 and all(x['returncode']==0 and not x['timed_out'] for x in frun['stages']))
check('future_history_exact',Decimal(frun['all_column50_seconds'])==prior and Decimal(frun['prior_consumed_seconds'])+Decimal(frun['current_charge_seconds'])==prior)
check('core_checked_three_stages',crun['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(crun['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] for x in crun['stages']))
check('source_candidate_exact',sdesc['candidate']['commit']==source_commit and sdesc['readback']['commit']==source_readback)
check('root_source_peer_exact',read(review_root/'SOURCE_REVIEW.json')['candidate']==source_commit and read(review_root/'SOURCE_REVIEW.json')['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED')
for p in sorted((future/'checked_packet').rglob('*')):
 if p.is_file() and not str(p.relative_to(future/'checked_packet')).endswith('.gz.b64.txt'):
  alias(p,'reference/FutureChecked/'+str(p.relative_to(future/'checked_packet')),origin=fdesc['candidate'])
alias(future/'CHECKED_PUBLICATION_COMPLETE.json','reference/FutureChecked/CHECKED_PUBLICATION_COMPLETE.json',origin=fdesc['candidate'])
alias(future/'checked_readback/SOURCE_READBACK.json','reference/FutureChecked/SOURCE_READBACK.json',binding(fdesc['readback']),fdesc['readback'])
for p in sorted((source_root/'packet').rglob('*')):
 if p.is_file():alias(p,'source_packet/'+str(p.relative_to(source_root/'packet')),origin=sdesc['candidate'])
alias(source_root/'PUBLICATION_COMPLETE.json','source_packet/PUBLICATION_COMPLETE.json',origin=sdesc['candidate'])
alias(source_root/'readback/SOURCE_READBACK.json','source_packet/SOURCE_READBACK.json',binding(sdesc['readback']),sdesc['readback'])
for p in sorted((review_root/'packet').rglob('*')):
 if p.is_file():alias(p,'source_review/'+str(p.relative_to(review_root/'packet')),origin={'commit':'c2cfe2339595b6a13e6992e9cd27dc0ecdd68d42'})
alias(review_root/'PUBLICATION_COMPLETE.json','source_review/PUBLICATION_COMPLETE.json',origin={'commit':'c2cfe2339595b6a13e6992e9cd27dc0ecdd68d42'})
alias(review_root/'readback/SOURCE_READBACK.json','source_review/SOURCE_READBACK.json',origin={'commit':'954741e363b1d0bf5ad241d92231dded7aea2ca5'})
alias(core/'INPUT_BINDINGS.json','reference/Core_INPUT_BINDINGS.json',crun['input_bindings'],cdesc['candidate'])
alias(registry_root/'EXTRA_CHECKED_OBJECTS.json','ancestor_registry/EXTRA_CHECKED_OBJECTS.json',origin={'scope':'Exact previously accepted standalone registry; full153 endpoint execution did not accept its new consumer.'})
check('ancestor_registry_frozen_source_pin',pin(registry_root/'EXTRA_CHECKED_OBJECTS.json')['sha256']==read(source_root/'packet/reference/Ancestor/EXACT_SAVED_OBJECT.json')['registry_identity']['sha256'])
old_by={r['module']:r for r in finput['objects']}
check('baseline_unique99',len(old_by)==len(finput['objects'])==99)
ancestor_deps=read(source_root/'packet/reference/Ancestor/DEPENDENCY_OBJECTS.json')
ancestor_rows=[(Path(p).stem,p,sha) for p,sha in ancestor_deps.items()]
shared=[n for n,_,_ in ancestor_rows if n in old_by]
new_ancestor=[n for n,_,_ in ancestor_rows if n not in old_by]+['ActualAncestorPhaseClosure']
check('ancestor_union_31_16_16',len(ancestor_rows)==31 and len(shared)==16 and len(new_ancestor)==16)
for n,_,sha in ancestor_rows:
 if n in old_by:check('ancestor_shared_identity:'+n,old_by[n]['binding']['sha256']==sha)
for r in cinput['objects']:
 check('core_dependency_subset:'+r['module'],r['module'] in old_by and r['binding']==old_by[r['module']]['binding'])
check('common_runtime_map',cinput['runtime_and_standard']==finput['runtime_and_standard'])
evidence_files={}
def collect(x):
 if isinstance(x,dict):
  if 'file' in x and all(k in x for k in pin_fields):
   if x['file'] in evidence_files:assert evidence_files[x['file']]==x
   evidence_files[x['file']]=x
  for v in x.values():collect(v)
 elif isinstance(x,list):
  for v in x:collect(v)
for n in new_ancestor:collect(registry['evidence'][n])
for f,desc in sorted(evidence_files.items()):
 alias(registry_root/f,'ancestor_registry/'+f,binding(desc),{'registry_module_subset':new_ancestor})
selected_registry={'schema':1,'status':'EXACT_16_PREVIOUSLY_CHECKED_REGISTRY_ROWS_SELECTED_WITHOUT_STAGE_REEXECUTION',
 'registry_file':'ancestor_registry/EXTRA_CHECKED_OBJECTS.json','registry_binding':pin(registry_root/'EXTRA_CHECKED_OBJECTS.json'),
 'prior_source_boundary':'source_packet/reference/Ancestor/EXACT_SAVED_OBJECT.json',
 'dependency_map':'source_packet/reference/Ancestor/DEPENDENCY_OBJECTS.json',
 'old99_intersection':shared,'new_modules':new_ancestor,
 'object_rows':{n:registry['objects'][n+'.olean'] for n in new_ancestor},
 'evidence_rows':{n:registry['evidence'][n] for n in new_ancestor},
 'imports':{n:registry['imports'][n] for n in new_ancestor},
 'saved_stage_count':sum(len(registry['evidence'][n]['stages']) for n in new_ancestor),
 'qualification':'Historical receipt/resource/source-materialization qualifications are retained exactly in the full registry and selected evidence. No historical native process, source checker or enumeration is repeated.',
 'original_ancestor_readback':None,'original_ancestor_readback_qualification':read(source_root/'packet/reference/Ancestor/ORIGINAL_BINDINGS.json')['readback_qualification'],
 'native_executions':0,'historical_checker_executions':0}
put(packet/'ANCESTOR_REGISTRY_SELECTION.json',selected_registry)
objects=[];restoration=[]
def restore_row(row,source_path):
 row=copy.deepcopy(row);src=Path(source_path);dst=root/'objects'/(row['module'].replace('.','/')+'.olean')
 check('saved_physical_object:'+row['module'],pin(src)==row['binding'])
 permissions=src.stat().st_mode&0o777
 if 'permissions' in row:check('saved_object_permissions:'+row['module'],permissions==row['permissions'])
 method=link(src,dst)
 row['path']=str(dst);row['permissions']=permissions
 check('restored_physical_object:'+row['module'],pin(dst)==row['binding'] and dst.stat().st_mode&0o777==permissions)
 objects.append(row);restoration.append({'module':row['module'],'source':str(src),'path':str(dst),'binding':row['binding'],'permissions':permissions,'method':method})
for row in finput['objects']:restore_row(row,row['path'])
def recent_row(module,folder,report,desc,receipt_file):
 obj=report['generated_objects'][module]
 stages=[x for x in report['stages'] if x['module']==module]
 assert len(stages)==3 and all(x['object']==obj and x['returncode']==0 and not x['timed_out'] for x in stages)
 return {'module':module,'binding':obj,'original_path':str(folder/'objects'/(module+'.olean')),'restoration':'exact_checked_result',
  'receipt_origins':[{'module':module,'origin':'checked_component_result','receipt_file':receipt_file,'receipt_binding':pin(folder/'LEAN_VERIFICATION.json'),
   'publication':desc['candidate'],'readback':desc['readback'],'saved_stage_records':stages}]}
for module in ['NineZeroLowFutureTransition','SeventeenOneU26OneReturn40FuturePorts51']:
 restore_row(recent_row(module,future,frun,fdesc,'reference/FutureChecked/LEAN_VERIFICATION.json'),future/'objects'/(module+'.olean'))
restore_row(recent_row('OneTenEightSeventeenNinePhase',core,crun,cdesc,'reference/FutureChecked/history/checked_variable_core/LEAN_VERIFICATION.json'),core/'objects/OneTenEightSeventeenNinePhase.olean')
for n in new_ancestor:
 old=registry['objects'][n+'.olean'];ev=registry['evidence'][n];receipt=read(registry_root/ev['receipt']['file'])
 check('selected_saved_threepass:'+n,old['original_standalone_threepass'] is True and len(ev['stages'])==3 and all(x['returncode']==0 for x in ev['stages']) and receipt['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and receipt['object']==old['binding'])
 row={'module':n,'binding':old['binding'],'original_path':old['path'],'restoration':'exact_previously_checked_registry_object',
  'receipt_origins':[{'module':n,'origin':'previously_checked_registry','registry_row':old,'evidence_row':ev,'evidence_root':'ancestor_registry/','native_processes_reexecuted':0}]}
 restore_row(row,registry_root/'objects'/(n+'.olean'))
by={r['module']:r for r in objects}
check('complete_unique118_objects',len(by)==len(objects)==118)
for n in new_ancestor:
 for dep in registry['imports'][n]:check('selected_import_resolution:'+n+':'+dep,dep in by)
for n,_,sha in ancestor_rows:check('ancestor_complete_saved31_map:'+n,n in by and by[n]['binding']['sha256']==sha)
check('ancestor_result_exact',by['ActualAncestorPhaseClosure']['binding']==binding(read(source_root/'packet/reference/Ancestor/EXACT_SAVED_OBJECT.json')['object']))
new_sources={}
source_names={'generic_source':'OneTenEightSeventeenFullPhase.lean','generic_audit':'OneTenEightSeventeenFullPhaseAudit.lean',
 'source':'SeventeenOneU26OneVariablePhaseExit.lean','audit':'SeventeenOneU26OneVariablePhaseExitAudit.lean'}
source_expected={x['path']:binding(x) for x in sdesc['sources']}
for key,name in source_names.items():
 src=source_root/'packet'/name
 alias(src,'source/'+name,source_expected[name],sdesc['candidate'])
 dst=root/'source'/name;dst.parent.mkdir(parents=True,exist_ok=True);assert not dst.exists()
 shutil.copyfile(src,dst);os.chmod(dst,0o444)
 check('unchanged_current_source:'+name,pin(dst)==source_expected[name])
 new_sources[key]={'path':str(dst),'relative_path':name,'binding':source_expected[name],'permissions':0o444}
component_imports={k:[line[len('import '):].strip() for line in Path(v['path']).read_text().splitlines() if line.startswith('import ')] for k,v in new_sources.items()}
expected_imports={'generic_source':['OneTenEightSeventeenNinePhase','NineZeroLowFutureTransition','ActualAncestorPhaseClosure'],
 'generic_audit':['OneTenEightSeventeenFullPhase'],'source':['SeventeenOneU26OneReturn40NextPorts51','SeventeenOneU26OneReturn40FuturePorts51','OneTenEightSeventeenFullPhase'],
 'audit':['SeventeenOneU26OneVariablePhaseExit']}
check('exact_four_component_import_lists',component_imports==expected_imports)
for dep in component_imports['generic_source']+component_imports['source']:
 check('current_component_import_resolution:'+dep,dep in by or dep=='OneTenEightSeventeenFullPhase')
for x in finput['runtime_and_standard']:
 assert pin(x['path'])==binding(x),x['path']
 assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
check('current1476_runtime_identity_and_permissions',len(finput['runtime_and_standard'])==1476)
inputs=copy.deepcopy(finput)
inputs.update({'status':'DISABLED_FIRST_FULL_STATE_ATTACHMENT_PREPARATION','source_commit':source_commit,'source_readback':source_readback,
 'source_root':source_packet_root,'module':'SeventeenOneU26OneVariablePhaseExit','component_order':['OneTenEightSeventeenFullPhase','SeventeenOneU26OneVariablePhaseExit'],
 'sources':new_sources,'objects':objects,'explicit_imports':component_imports['source'],'explicit_project_imports':component_imports['source'],
 'component_imports':component_imports,'runtime_map_reused_from':{'candidate':fdesc['candidate'],'readback':fdesc['readback'],'input_bindings':pin(future/'INPUT_BINDINGS.json'),'successful_six_stage_postchecks':True,'standard_objects':1471,'runtime_components':5},
 'search_path':{**finput['search_path'],'LEAN_PATH':str(root/'objects')+':'+str(Path(finput['runtime_root'])/'lean4/lib/lean')}})
put(packet/'INPUT_BINDINGS.json',inputs)
before=(future/'verify_six_stages.py').read_text()
changes=[
 ("assert len(inputs['objects'])==99 and len(inputs['runtime_and_standard'])==1476","assert len(inputs['objects'])==118 and len(inputs['runtime_and_standard'])==1476"),
 ("return {'input_objects':99,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}","return {'input_objects':118,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}"),
 ("assert authority['source_commit']==inputs['source_commit']=='31f1fdd0f481fc812dd65e249d3172f81e9165f4'","assert authority['source_commit']==inputs['source_commit']=='"+source_commit+"'"),
 ("module=inputs['module'];assert module=='SeventeenOneU26OneReturn40FuturePorts51'","module=inputs['module'];assert module=='SeventeenOneU26OneVariablePhaseExit'"),
 ("assert inputs['explicit_imports']==['SeventeenOneU26OneReturn40NextPorts51', 'NineZeroLowFutureTransition']","assert inputs['explicit_imports']==['SeventeenOneU26OneReturn40NextPorts51', 'SeventeenOneU26OneReturn40FuturePorts51', 'OneTenEightSeventeenFullPhase']"),
 ("for fresh_module in ['NineZeroLowFutureTransition', 'SeventeenOneU26OneReturn40FuturePorts51']:","for fresh_module in ['OneTenEightSeventeenFullPhase', 'SeventeenOneU26OneVariablePhaseExit']:"),
 ("assert prior==Decimal('921.7419381429926') and history['cost_reset'] is False","assert prior==Decimal('1019.6252141409926') and history['cost_reset'] is False"),
 ("component_specs=[['NineZeroLowFutureTransition', 'generic_source', 'generic_audit', ['future_ten_nine_zero_low_entry', 'future_nine_zero_next_low_support'], []], ['SeventeenOneU26OneReturn40FuturePorts51', 'source', 'audit', ['same_u26_one_return40_future_ports51'], ['literal_same_u26_one_return40_future_ports51']]]",
  "component_specs=[['OneTenEightSeventeenFullPhase', 'generic_source', 'generic_audit', ['same_complete_two_phase_first_exit'], ['literal_same_complete_two_phase_first_exit']], ['SeventeenOneU26OneVariablePhaseExit', 'source', 'audit', ['same_u26_one_variable_phase_first_exit'], ['literal_same_u26_one_variable_phase_first_exit']]]")
]
after=before;groups=[]
for index,(old,new) in enumerate(changes):
 check('unique_runner_forward:'+str(index+1),after.count(old)==1)
 after=after.replace(old,new);groups.append({'index':index+1,'before':old,'after':new})
inverse=after
for group in reversed(groups):
 check('unique_runner_inverse:'+str(group['index']),inverse.count(group['after'])==1)
 inverse=inverse.replace(group['after'],group['before'])
check('whole_runner_inverse_to_checked_future',inverse==before)
(packet/'verify_six_stages.py').write_text(after)
put(packet/'RUNNER_DELTA.json',{'schema':1,'before_file':'reference/FutureChecked/verify_six_stages.py','before_binding':pin(future/'verify_six_stages.py'),
 'after_file':'verify_six_stages.py','after_binding':pin(packet/'verify_six_stages.py'),'groups':groups,'exact_forward_and_inverse':True,
 'unchanged':'Native engine, stop-first-failure, source/object/runtime pre/postchecks, strict axiom parser, authority/publication pins, resource setup, durable charge and cleanup are byte-identical outside these eight substitutions.',
 'native_execution':False})
history={'schema':1,'status':'COMPLETE_HISTORY_THROUGH_CHECKED_FUTUREPORTS_ALIAS_RETRY','prior_consumed_seconds':str(prior),'cost_reset':False,
 'previous_consumed_seconds':frun['prior_consumed_seconds'],'previous_history_file':'reference/FutureChecked/PRIOR_ATTEMPT_HISTORY.json','previous_history_binding':pin(future/'PRIOR_ATTEMPT_HISTORY.json'),
 'new_closed_attempt':{'candidate':fdesc['candidate'],'readback':fdesc['readback'],'session':70297,'report_file':'reference/FutureChecked/LEAN_VERIFICATION.json','report_binding':pin(future/'LEAN_VERIFICATION.json'),
 'closed_file':'reference/FutureChecked/CLOSED_SESSION.json','closed_binding':pin(future/'checked_packet/CLOSED_SESSION.json'),'charge_seconds':frun['current_charge_seconds'],'stage_count':6,'status':frun['status'],'generated_objects':frun['generated_objects']},
 'all_prior_failures_and_successful_supplier_costs_preserved':True,'accepted_supplier_reruns':0,'new_native_processes':0,'P196':'UNDECIDED'}
put(packet/'PRIOR_ATTEMPT_HISTORY.json',history)
put(packet/'DISABLED_AUTHORITY.json',{'schema':1,'status':'DISABLED_PENDING_ROOT_CURRENT_CONTROL_REVIEW_AND_FRESH_AUTHORITY','native_enabled':False,
 'agent':468,'fence':4,'task_id':'p196-f86-u26-one-sevenrows49-column50-continuation','source_commit':source_commit,'source_readback':source_readback,
 'root_source_peer':{'commit':'c2cfe2339595b6a13e6992e9cd27dc0ecdd68d42','readback':'954741e363b1d0bf5ad241d92231dded7aea2ca5'},
 'new_processes_allowed':0,'prior_consumed_seconds':str(prior),'old_grant_consumed':True,'fresh_native_authority_required':True})
put(packet/'CURRENT_DEPENDENCY_RESOLUTION.json',{'schema':1,'status':'ALL_IMPORTED_SUPPLIER_OBJECTS_ALREADY_CHECKED_CURRENT_TARGETS_UNCOMPILED',
 'source':sdesc['candidate'],'source_readback':sdesc['readback'],'root_source_peer':{'commit':'c2cfe2339595b6a13e6992e9cd27dc0ecdd68d42','readback':'954741e363b1d0bf5ad241d92231dded7aea2ca5'},
 'future_checked':fdesc['candidate'],'future_readback':fdesc['readback'],'future_objects':frun['generated_objects'],
 'core_checked':cdesc['candidate'],'core_readback':cdesc['readback'],'core_object':crun['generated_objects'],
 'ancestor_original':read(source_root/'packet/reference/Ancestor/ORIGINAL_BINDINGS.json'),
 'historical_wording':'Frozen source/peer records stating FuturePorts failed or pending describe their publication-time phase. Their bytes are preserved. The current six-stage FuturePorts success resolves the dependency prospectively without changing either full-phase source or audit.',
 'union':{'baseline_physical_objects':99,'recent_checked_results_added':3,'ancestor_registry_added':16,'ancestor_shared31_map':16,'total_unique_physical_objects':118},
 'additional_actual_caller_premises':0,'new_native_processes':0,'phase_B_new_mathematics_owner':'Root','full_original196_endpoint_compiled':False,'canonical_pool_admission':False})
put(packet/'INPUT_DELTA.json',{'schema':1,'before_file':'reference/FutureChecked/INPUT_BINDINGS.json','before_binding':pin(future/'INPUT_BINDINGS.json'),
 'after_file':'INPUT_BINDINGS.json','after_binding':pin(packet/'INPUT_BINDINGS.json'),'baseline99_rows_preserved_except_local_path':True,
 'new_modules':list(frun['generated_objects'])+list(crun['generated_objects'])+new_ancestor,
 'old99_paths_are_retained_in_reference':True,'runtime1476_rows_unchanged':True,'source_files_unchanged_from6c12':True,
 'native_import_count':118,'standard1471_runtime5':True,'supplier_stages_reexecuted':0})
put(packet/'OBJECT_RESTORATION.json',{'schema':1,'status':'PASS_118_EXACT_RESTORED_INPUTS','rows':restoration,
 'receipt_origins':sum(len(x['receipt_origins']) for x in objects),'native_executions':0,'accepted_supplier_replays':0})
put(packet/'SOURCE_BINDINGS.json',{'schema':1,'source':sdesc['candidate'],'source_readback':sdesc['readback'],'files':new_sources,
 'generic_arguments':31,'actual_arguments':50,'outer_guards':12,'late_guards':5,'full_parent_and_literal_retained':True,'source_edit':False,'audit_edit':False})
for name in ['verify_six_stages.py','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','DISABLED_AUTHORITY.json']:
 link(packet/name,root/name)
for n in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json']:check('disabled_no_execution_file:'+n,not (root/n).exists())
for n in ['OneTenEightSeventeenFullPhase','SeventeenOneU26OneVariablePhaseExit']:check('no_target_object:'+n,not (root/'objects'/(n+'.olean')).exists())
check('one_cpu3_available',3 in os.sched_getaffinity(0))
check('prior_cost_no_reset',Decimal(history['previous_consumed_seconds'])+Decimal(history['new_closed_attempt']['charge_seconds'])==prior)
check('strict_generic_and_actual_audit_queries',[(k,[x for x in Path(v['path']).read_text().splitlines() if x.startswith('#print axioms ')]) for k,v in new_sources.items()]==[
 ('generic_source',['#print axioms same_complete_two_phase_first_exit']),('generic_audit',['#print axioms literal_same_complete_two_phase_first_exit']),
 ('source',['#print axioms same_u26_one_variable_phase_first_exit']),('audit',['#print axioms literal_same_u26_one_variable_phase_first_exit'])])
put(packet/'PREPARATION_SCOPE.json',{'schema':1,'status':'DISABLED_FIRST_SIX_STAGE_FULL_STATE_ATTACHMENT_PREPARATION','target_modules':inputs['component_order'],
 'source':sdesc['candidate'],'source_readback':sdesc['readback'],'source_peer':{'commit':'c2cfe2339595b6a13e6992e9cd27dc0ecdd68d42','readback':'954741e363b1d0bf5ad241d92231dded7aea2ca5'},
 'target_processes_proposed':6,'native_enabled':False,'current_native_authority':None,'accepted_objects':118,'standard_objects':1471,'runtime_components':5,
 'limits':{'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3},
 'prior_consumed_seconds':str(prior),'whole_original196_endpoint':False,'same_witness_preserved':True,'additional_actual_caller_premises':0,
 'qualifications':['Only current full-phase modules are proposed for new compilation; accepted supplier stages are not repeated.',
 'Historical ancestor receipts without a separate measured resource file retain that qualification; no retrospective measured-resource field is invented.',
 'The full source and its peer retain frozen preparation-phase pending wording, resolved separately by current checked supplier receipts.',
 'Root owns the distinct phase-B first-non-nine-exit mathematical extension. This packet keeps6c12 unchanged.',
 'A current Root control review and fresh explicit native authority are still required.'],
 'P196':'UNDECIDED'})
put(packet/'MATERIALIZATION_ALIASES.json',{'schema':1,'files':aliases,'all_complete_local_bytes_hash_verified':True,'new_native_processes':0})
link(__file__,packet/'PREPARE_FULL_PHASE.py')
report={'schema':1,'status':'PASS_DISABLED_FULL_STATE_ATTACHMENT_PREPARATION_DATA','records':records,'passed':len(records),'failed':0,
 'physical_objects':118,'runtime_and_standard':1476,'sources':4,'current_runner_groups':len(groups),'prior_consumed_seconds':str(prior),
 'old99_rows_reused':True,'new_checked_results':3,'new_ancestor_registry_rows':16,'selected_old_saved_stages':48,
 'new_native_processes':0,'accepted_supplier_replays':0,'historical_suites_executed':0}
put(packet/'PREPARATION_DATA.json',report);link(packet/'PREPARATION_DATA.json',root/'PREPARATION_DATA.json')
rows=[]
for p in sorted(packet.rglob('*')):
 if p.is_file():rows.append({'path':str(p.relative_to(packet)),**pin(p)})
put(packet/'PREPARATION_MANIFEST.json',{'schema':1,'scope':'All complete packet bodies except this manifest itself','files':rows,'total_bytes':sum(x['bytes'] for x in rows)})
put(root/'PREPARATION_ATTEMPT.json',{'schema':1,'status':'CLOSED_PASS_DATA_ONLY','current_records':len(records),'native_processes':0,'historical_suites_executed':0})
print(json.dumps({'status':report['status'],'records':len(records),'objects':118,'runtime':1476,'sources':4,'runner_groups':len(groups),'files':len(rows)+1,
 'runner':pin(root/'verify_six_stages.py'),'inputs':pin(root/'INPUT_BINDINGS.json'),'prior_consumed_seconds':str(prior)}))

