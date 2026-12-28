from pathlib import Path
import ast,hashlib,json,sys
root=Path(sys.argv[1]);records=[]
def read(n):return (root/n).read_text()
def data(n):return json.loads(read(n))
def pin(t):
 b=t.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def check(n,v):
 records.append(dict(label=n,passed=bool(v)))
 assert v,n
cfg=data('PREPARATION_CONFIG.json');x=data('INPUT_BINDINGS.json');old=data('reference/ROOT160_INPUT_BINDINGS.json')
run=read('verify_three_stages.py');base=read('reference/ROOT160_VERIFY_THREE_STAGES.py')
delta=data('EXACT_RUNNER_BINDING_DELTA.json');auth=data('PRELAUNCH_AUTHORITY.json')
claim=data('ACTUAL_NATIVE_CLAIM.json')['task'];pub=data('PRELAUNCH_PUBLICATION.json')
hist=data('PRIOR_ATTEMPT_HISTORY.json');parent=data('reference/ANCESTOR_TRANSITION_LEAN_VERIFICATION.json')
phys=data('PHYSICAL_OVERLAY_READBACK.json');ledger=data('ZERO_CURRENT_NATIVE_LEDGER.json')
scope=data('CONTROL_SCOPE.json');api=data('reference/SOURCE_PUBLIC_INTERFACES.json')
check('current whole runner',pin(run)==cfg['runner']==delta['current'])
check('checked baseline whole runner',pin(base)==cfg['baseline_runner']==delta['baseline'])
check('seven exact binding groups',len(delta['operations'])==7)
forward=base
for o in delta['operations']:
 check('forward group '+o['label'],forward.count(o['before'])==o['count'])
 forward=forward.replace(o['before'],o['after'])
check('whole forward',forward==run)
inverse=run
for o in reversed(delta['operations']):
 check('inverse group '+o['label'],inverse.count(o['after'])==o['count'])
 inverse=inverse.replace(o['after'],o['before'])
check('whole inverse',inverse==base)
check('whole stage engine and cleanup preserved',run[run.index('current_charge=Decimal(0)'):]==base[base.index('current_charge=Decimal(0)'):])
tree=ast.parse(run);bt=ast.parse(base)
check('AST parses',isinstance(tree,ast.Module))
for name in ['pin','stamp','save','check_generated','axiom_reports']:
 a=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name==name)
 b=next(n for n in bt.body if isinstance(n,ast.FunctionDef) and n.name==name)
 check('unchanged helper '+name,ast.get_source_segment(run,a)==ast.get_source_segment(base,b))
check('exact count guard',"len(inputs['objects'])==66 and len(inputs['runtime_and_standard'])==1476" in run)
check('actual task snapshot',claim==cfg['actual_native_claim']==auth['task']==scope['actual_native_claim'])
check('exact owner task fence',(claim['taskId'],claim['agentNumber'],claim['owner'],claim['fence'])==('p196-f86-normal-sixteen-upper-nine-ancestor-run-native-first',468,'bowen',1))
check('historical issuance shape',claim['status']=='active' and claim['resultEventId'] is None and claim['expiresAt']>claim['updatedAt'])
check('precise called authority guards',"authority['agent']==468 and authority['fence']==1" in run and "authority['task']['taskId']=='p196-f86-normal-sixteen-upper-nine-ancestor-run-native-first'" in run and "authority['task']['agentNumber']==468 and authority['task']['fence']==1" in run)
check('native disabled',auth['native_enabled'] is False and scope['current_native_authorization'] is False)
check('current Root control review pending',auth['root_review_complete'] is False and auth['root_review_file'] is None)
check('disabled publication',pub['status']=='BLOCKED_PENDING_ROOT_REVIEW_AND_ACTIVATION' and pub['commit'] is None)
for fragment in ["assert authority['native_enabled'] is True","assert authority['root_review_complete'] is True","assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'"]:
 check('mandatory blocking guard '+fragment,fragment in run)
check('one attempt stop first failure',auth['one_attempt_only'] is True and auth['stop_on_first_failure'] is True)
check('exact limits',auth['limits']==cfg['limits']==scope['limits']==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=2))
check('three planned new stages',auth['new_processes_allowed']==3 and auth['accepted_parent_reruns_allowed']==0)
check('source fence2 distinct from native fence1',scope['actual_source_task']['fence']==2 and scope['actual_native_claim']['fence']==1)
check('current source and sidecar',x['source_commit']==cfg['source_commit']=='8cbd9e555fcbf69804f44c565d6c3132970cd2c6' and x['source_readback']==cfg['source_readback']=='bd6594283514143592fd3a81a3a779bf63586163')
check('source guard exact',"authority['source_commit']==inputs['source_commit']=='8cbd9e555fcbf69804f44c565d6c3132970cd2c6'" in run)
check('old65 plus one unique',len(old['objects'])==65 and len(x['objects'])==66 and len({r['module'] for r in x['objects']})==66)
for i,previous in enumerate(old['objects']):
 current=x['objects'][i]
 check('preserved input '+previous['module'],{**current,'path':previous['path']}==previous and current['path']==str(root/'objects'/(current['module'].replace('.','/')+'.olean')))
new=x['objects'][-1]
check('sole added checked object',new['module']==cfg['parent_checked']['module'] and new['binding']==cfg['parent_checked']['object'])
check('parent immutable provenance',new['provenance']['checked_commit']=='b28475456a37f9815b5920f0edc95f00a093e4aa')
check('parent three saved stages',parent['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(parent['stages'])==3 and all(s['returncode']==0 and s['timed_out'] is False for s in parent['stages']))
check('parent same exact object all stages',all(s['object']==new['binding'] for s in parent['stages']) and parent['generated_objects'][new['module']]==new['binding'])
check('whole1476 runtime map unchanged',x['runtime_and_standard']==old['runtime_and_standard'])
check('1471 standard and five runtime',len(x['runtime_and_standard'])==1476 and sum(r['kind']=='standard' for r in x['runtime_and_standard'])==1471)
check('unchanged PATH and library path',x['search_path']['PATH']==old['search_path']['PATH'] and x['search_path']['LD_LIBRARY_PATH']==old['search_path']['LD_LIBRARY_PATH'])
check('exact two-root search path',x['search_path']['LEAN_PATH'].split(':')==[str(root/'objects'),old['search_path']['LEAN_PATH'].split(':')[1]])
check('sole checked-parent direct import',x['explicit_imports']==x['explicit_project_imports']==['NormalSixteenSixRowsAncestorTransition'])
check('current module',x['module']==cfg['module']=='NormalSixteenUpperNineAncestorRun')
for kind,suffix in [('source','.lean'),('audit','Audit.lean')]:
 d=x['sources'][kind];t=read('source/'+cfg['module']+suffix)
 check(kind+' whole bytes',pin(t)==cfg[kind]==d['binding'])
 check(kind+' called cwd and relative path',d['relative_path']==cfg['module']+suffix and d['path']==str(root/'source'/(cfg['module']+suffix)) and d['permissions']==0o444)
names=['same_upper_nine_successor','same_upper_nine_preserves_on_upper','same_upper_nine_has_finite_matched_exit','same_u26_nine_one_nine_upper_has_finite_matched_exit']
node=next(n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='names' for t in n.targets))
check('four exact parsed query names',ast.literal_eval(node.value)==names)
check('exact source namespace',"source_names=['P196.Research.NormalSixteenUpperNineAncestorRun.'+x for x in names]" in run)
check('exact audit namespace',"audit_names=['P196.Research.NormalSixteenUpperNineAncestorRunAudit.literal_'+x for x in names]" in run)
for kind,suffix,prefix in [('source','.lean',''),('audit','Audit.lean','literal_')]:
 text=read('source/'+cfg['module']+suffix)
 check(kind+' actual print sequence',[l.split('#print axioms ',1)[1] for l in text.splitlines() if l.startswith('#print axioms ')]==[prefix+n for n in names])
check('interfaces29 30 30 51',[r['arity'] for r in api['generic_interfaces']]+[len(api['actual51_arguments'])]==[29,30,30,51])
check('no extra actual premise',api['additional_actual_premises']==0)
check('physical streaming checks complete',phys['status']=='PASS_STREAMED_EXACT66_OVERLAY_1471_STANDARD_5_RUNTIME_NO_NATIVE' and phys['all_runtime_and_standard_bindings_and_permissions_matched'] is True)
check('complete66 hardlinks',phys['object_count']==phys['hardlinked_objects']==66 and all(r['actual_inode_equal'] is True for r in phys['objects']))
check('prior object permissions unchanged',phys['existing_object_permissions_unchanged'] is True)
check('current first attempt costs preserved',hist['prior_consumed_seconds']=='0' and hist['cost_reset'] is False and hist['prior_current_candidate_attempts']==0)
check('whole parent history retained',hist['retained_parent_history']==data('reference/ROOT160_PRIOR_ATTEMPT_HISTORY.json'))
check('parent checked cost separate',hist['parent_checked']=='b28475456a37f9815b5920f0edc95f00a093e4aa' and hist['parent_charge_seconds_separate']=='35.102515769')
check('no parent stage rerun',hist['accepted_parent_stages_rerun']==phys['native_processes_started']==ledger['accepted_parent_stages_rerun']==0)
check('all provider and native counters zero',all(ledger[k]==0 for k in ['native_processes_started','provider_LOG_calls','provider_ART_calls','decoders','original_verifiers']))
check('new actual outputs null',ledger['actual_object'] is None and ledger['actual_stages']==[])
check('no execution receipt or object',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists() and not (root/'objects'/(cfg['module']+'.olean')).exists())
check('no full runtime equivalence or admission claim',scope['whole5145_runtime_equivalence_claimed'] is False and scope['canonical_pool_admission'] is False)
check('no unjustified closure or reflected C claim',scope['all_six_row_union_closed'] is False and scope['unconditional_reflected_C_one_claimed'] is False)
f=data('history/MATERIALIZATION_SELECTOR_FAILURE.json');r=data('MATERIALIZATION_RESUME.json')
check('initial DATA selector failure preserved',f['native_processes_started']==0 and f['source_changed'] is False)
check('exact descriptor correction',r['corrected_descriptor_file_keys'] is True and r['corrected_full_fingerprint_fields'] is True and r['initial_streaming_hash_preflight_reused_without_rerun'] is True)
for k,n in [('runner','verify_three_stages.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json')]:
 check('disabled publication whole '+k,pub[k]==pin(read(n)))
report=dict(schema=1,status='PASS_CURRENT_DISABLED_CONTROL_DATA',checks=len(records),failed=0,records=records,
 source_author134_checks_rerun=False,prior_native_stages_rerun=0,current_native_processes_started=0,
 claim_snapshot_is_not_activation=True,source_status='SOURCE_ONLY_UNCOMPILED',current_root_control_review_pending=True,P196='UNDECIDED')
with Path(sys.argv[2]).open('x') as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:report[k] for k in ['status','checks','failed','current_native_processes_started']}))
