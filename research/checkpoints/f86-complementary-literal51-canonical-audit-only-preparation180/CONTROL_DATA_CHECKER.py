from pathlib import Path
from decimal import Decimal
import ast,hashlib,json,stat,time
root=Path(__file__).resolve().parent
records=[]
def check(n,ok,d=None):
    records.append({'name':n,'ok':bool(ok),**({} if d is None else {'detail':d})})
    assert ok,n
def text(n):return (root/n).read_text()
def data(n):return json.loads(text(n))
def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def reverse(s,ops):
    for x in reversed(ops):
        if x.get('kind')=='anchored_final_suffix':
            check('suffix inverse '+x['label'],s.endswith(x['after']))
            s=s[:-len(x['after'])]+x['before']
        else:
            check('unique inverse '+x['label'],s.count(x['after'])==1)
            s=s.replace(x['after'],x['before'])
    return s
runner=text('verify_literal_audit_only.py');base=text('reference/EXECUTED_CANONICAL_AUDIT_RUNNER.py');rd=data('RUNNER_DELTA.json')
check('current runner binding',fp(runner.encode())==rd['current'])
check('baseline executed runner binding',fp(base.encode())==rd['baseline'] and rd['baseline']['sha256']=='61edda792b56c9914bf47197be08bebe368465d14d23ee864784a31fbfc63266')
check('nine whole runner inverses',len(rd['operations'])==9 and reverse(runner,rd['operations'])==base)
forward=base
for x in rd['operations']:
    check('unique forward '+x['label'],forward.count(x['before'])==1)
    forward=forward.replace(x['before'],x['after'])
check('whole forward runner',forward==runner)
it=text('INPUT_BINDINGS.json');inputs=json.loads(it);di=data('INPUT_DELTA.json');oldtext=reverse(it,di['operations']);old=json.loads(oldtext)
check('six whole input inverses',len(di['operations'])==6 and fp(oldtext.encode())==di['baseline'] and di['baseline']['sha256']=='b1c2070514a8a341c7f8bc7556aac54778ddabb8e1e4205fef18c6d99d66a33e' and fp(it.encode())==di['current'])
for k in ['objects','runtime_and_standard','search_path','explicit_imports','explicit_project_imports','reused_compiled_object','saved_stage_evidence','saved_report_binding','source_commit','source_readback','component_order']:
    check('unchanged input '+k,inputs[k]==old[k])
check('70 imports 1476 runtime',len(inputs['objects'])==70 and len(inputs['runtime_and_standard'])==1476)
check('two exact sources',len(inputs['sources'])==2 and inputs['sources']['source']['binding']==old['sources']['source']['binding'] and inputs['sources']['audit']['binding']['sha256']=='e429b14686d3cde7327265e761d1d269771c3cb9094cb387aad0afe671309c46' and inputs['sources']['audit']['binding']['bytes']==81862)
check('canonical filename',inputs['sources']['audit']['relative_path']=='NormalSixteenHighBoundaryComplementaryEntryAudit.lean')
check('current audit addresses',inputs['audit_commit']=='5919be1c54f4a84ef7ba7be97d54cf7e9889fca4' and inputs['audit_readback']=='03d1affe8fe6a8e57d0a6fa100c8f2787d09ce98')
check('latest marker addresses',inputs['failed_attempt_commit']=='beb74de5675d3db4c9a0562853e589d3b7964741' and inputs['failed_attempt_readback']=='d2fc10da8329104da8761a973198e8be2b2ebe19')
check('original compile replay origin distinct',inputs['saved_compile_replay_commit']=='436f56062df68f07a19de819b8e057ce29a24ae5' and "'compile_and_replay_reused_from':inputs['saved_compile_replay_commit']" in runner)
a=ast.parse(runner);ba=ast.parse(base)
def named(tree,n):return next(x for x in ast.walk(tree) if isinstance(x,ast.FunctionDef) and x.name==n)
def assignment(tree,n):return next(x.value for x in tree.body if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id==n for t in x.targets))
def same(x,y):return ast.dump(x,include_attributes=False)==ast.dump(y,include_attributes=False)
for n in ['pin','stamp','save','check_generated','axiom_reports','setup']:
    check('unchanged function '+n,same(named(a,n),named(ba,n)))
for n in ['limits','flags','stages','objects']:
    check('unchanged control '+n,same(assignment(a,n),assignment(ba,n)))
stages=assignment(a,'stages')
check('one literal stage only',isinstance(stages,ast.List) and len(stages.elts)==1 and ast.literal_eval(stages.elts[0].elts[2])=='literal_audit')
expected=['P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit.literal_high_future_nine_keeps_lower_one','P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit.literal_high_future_two_nines_enter_complementary','P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit.literal_same_u26_nine_one_nine_high_two_nines_enter_complementary']
check('three complete query names',ast.literal_eval(stages.elts[0].elts[4])==expected)
calls=[x for x in ast.walk(a) if isinstance(x,ast.Call) and isinstance(x.func,ast.Attribute) and isinstance(x.func.value,ast.Name) and x.func.value.id=='subprocess']
check('sole Popen',len(calls)==1 and calls[0].func.attr=='Popen')
check('durable cleanup unchanged',same(next(x for x in a.body if isinstance(x,ast.Try)).handlers[0],next(x for x in ba.body if isinstance(x,ast.Try)).handlers[0]))
check('exact current tuple guards',runner.count("authority['fence']==2")==1 and runner.count("authority['task']['fence']==2")==1 and "authority['task']['agentNumber']==468" in runner and "authority['task']['owner']=='bowen'" in runner and "authority['task']['taskId']=='p196-f86-normal-sixteen-complementary-entry-native'" in runner)
check('disabled guards intact',data('PRELAUNCH_AUTHORITY.json')['native_enabled'] is False and data('PRELAUNCH_PUBLICATION.json')['status']=='DISABLED_PRELAUNCH_NOT_PUBLISHED' and data('RESTORATION_READBACK.json')['status']=='DISABLED_PENDING_ROOT_PHYSICAL_RESTORATION_REVIEW')
check('no marked source invoked','AuditMarked.lean' not in runner and not (root/'MARKER_PLAN.json').exists() and not (root/'markers').exists())
check('no native started',not (root/'LEAN_VERIFICATION.json').exists() and not (root/'ACTIVATION_CONSUMED.json').exists())
p=data('reference/FAILED_LEAN_VERIFICATION.json');d=data('reference/PREVIOUS_DIRECT_AUDIT_REPORT.json');m=data('reference/LATEST_MARKER_FAILURE_REPORT.json');h=data('PRIOR_ATTEMPT_HISTORY.json');saved=inputs['reused_compiled_object']['binding'];module=inputs['module']
check('saved original stage provenance',p['status']=='FAILED' and [x['returncode'] for x in p['stages']]==[0,0,-9] and [x['timed_out'] for x in p['stages']]==[False,False,True] and all(x['object']==saved for x in p['stages']))
check('saved direct audit failure',d['status']=='FAILED' and len(d['stages'])==1 and d['stages'][0]['returncode']==-9 and d['stages'][0]['timed_out'] is True)
check('saved marker failure',m['status']=='DIAGNOSTIC_FAILED' and len(m['stages'])==1 and m['stages'][0]['returncode']==-9 and m['stages'][0]['timed_out'] is True and m['marker_observation']['last_complete_label']=='06_BEFORE_LITERAL_51')
check('same saved object in every attempt',all(x['generated_objects']=={module:saved} for x in [p,d,m]))
check('same compiled source in every attempt',all(x['sources']['source']['binding']==inputs['sources']['source']['binding'] for x in [p,d,m]))
check('no repeated compile replay',all(x['source_compile_processes_started']==0 and x['official_replay_processes_started']==0 for x in [d,m]))
check('complete cost joins',p['all_component_seconds']=='99.950501958' and d['prior_consumed_seconds']==p['all_component_seconds'] and d['all_component_seconds']=='166.506274374' and m['prior_consumed_seconds']==d['all_component_seconds'] and m['all_component_seconds']==h['prior_consumed_seconds']=='237.226625980' and h['cost_reset'] is False)
check('exact cost arithmetic',sum(Decimal(v) for v in [p['prior_consumed_seconds'],p['current_charge_seconds'],d['current_charge_seconds'],m['current_charge_seconds']])==Decimal('237.226625980'))
check('separate parent retained',h['parent_high_boundary_seconds_separate']=='155.096689046')
peer=data('reference/ROOT_SOURCE_REVIEW.json');side=data('reference/ROOT_SOURCE_REVIEW_READBACK.json')
check('genuine whole peer binding',fp(text('reference/ROOT_SOURCE_REVIEW.json').encode())==side['files']['ROOT_SOURCE_REVIEW.json'])
check('genuine current47 source checks',peer['candidate']['commit']==inputs['audit_commit'] and peer['readback']['commit']==inputs['audit_readback'] and len(peer['checks'])==47 and all(x['pass'] for x in peer['checks']) and peer['native_authority'] is False)
start=time.monotonic_ns();counts={};bad=[]
def physical(kind,rows):
    for r in rows:
        try:
            q=Path(r['path'])
            if pin(q)!=r['binding']:bad.append({'kind':kind,'path':str(q),'error':'content mismatch'})
            if 'permissions' in r and stat.S_IMODE(q.stat().st_mode)!=r['permissions']:bad.append({'kind':kind,'path':str(q),'error':'permission mismatch'})
        except BaseException as e:bad.append({'kind':kind,'path':r['path'],'error':str(e)})
    counts[kind]=len(rows)
physical('objects',inputs['objects'])
physical('runtime_and_standard',[{'path':r['path'],'binding':{k:r[k] for k in ['bytes','sha256','git_blob_sha1','mode']},'permissions':r['permissions']} for r in inputs['runtime_and_standard']])
physical('sources',list(inputs['sources'].values()))
physical('reused_unaccepted_object',[{**inputs['reused_compiled_object'],'permissions':data('RESTORATION_READBACK.json')['reused_object_permissions']}])
physical('saved_original_stage_files',inputs['saved_stage_evidence'])
physical('saved_original_report',[{'path':str(root/'reference/FAILED_LEAN_VERIFICATION.json'),'binding':inputs['saved_report_binding']}])
physical('recent_failures_and_current_peer',[inputs[k] for k in ['latest_audit_failure_report','previous_direct_audit_report','genuine_audit_source_review']])
seconds=str(Decimal(time.monotonic_ns()-start)/Decimal(1000000000))
check('complete streaming preflight',not bad,{'counts':counts,'failures':bad,'seconds':seconds})
receipt={'schema':1,'status':'PASS_AUTHOR_DISABLED_STREAMING_MATERIALIZATION','input_bindings':fp(it.encode()),'runner':fp(runner.encode()),'counts':counts,'failures':bad,'physical_seconds':seconds,'saved_object':saved,'saved_object_permissions':stat.S_IMODE(Path(inputs['reused_compiled_object']['path']).stat().st_mode),'sources':inputs['sources'],'native_calls':0,'root_review_pending':True,'authority_remains_disabled':True}
(root/'MATERIALIZATION_READBACK.json').write_text(json.dumps(receipt,indent=2)+'\n')
report={'schema':1,'status':'PASS_DISABLED_CANONICAL_AUDIT_ONLY_CURRENT_CONTROLS','checks':len(records),'failures':[x for x in records if not x['ok']],'records':records,'native_calls':0,'author_or_historical_suites_replayed':0,'controller_not_imported_or_executed':True,'physical_preflight':receipt}
(root/'CONTROL_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(records),'failures':report['failures'],'physical_counts':counts,'physical_seconds':seconds,'native_calls':0}))
