from pathlib import Path
import ast, hashlib, json
root=Path(__file__).resolve().parent
def read(p): return (root/p).read_text()
def fp(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
old=read('candidate/reference/REVIEWED_RUNNER.py')
new=read('candidate/verify_three_stages.py')
delta=json.loads(read('candidate/RUNNER_HISTORICAL_LIMIT_DELTA.json'))
scope=json.loads(read('candidate/PRE_NATIVE_FAILURE_SCOPE.json'))
terminal=json.loads(read('candidate/failure/EXEC_TERMINAL_RECEIPT.json'))
stderr=read('candidate/failure/NATIVE_STDERR.txt')
first=json.loads(read('historical/LEAN_VERIFICATION.json'))
review=json.loads(read('historical/ROOT_ACTUAL_FAILURE_REVIEW.json'))
before=delta['operation']['before'];after=delta['operation']['after']
records=[]
def check(name,condition,evidence=None):
 records.append({'name':name,'pass':bool(condition),'evidence':evidence})
check('Exact failed reviewed runner',fp(old)==delta['before'],fp(old))
check('Exact proposed runner',fp(new)==delta['after'],fp(new))
check('One old literal',old.count(before)==1)
check('One new literal',new.count(after)==1)
check('Whole forward substitution',old.replace(before,after,1)==new)
check('Whole inverse substitution',new.replace(after,before,1)==old)
check('Exact forty-six added bytes',len(new.encode())-len(old.encode())==46)
old_ast=ast.parse(old);new_ast=ast.parse(new)
check('Same number of top-level commands',len(old_ast.body)==len(new_ast.body))
different=[i for i,(a,b) in enumerate(zip(old_ast.body,new_ast.body)) if ast.dump(a,include_attributes=False)!=ast.dump(b,include_attributes=False)]
check('Only one top-level assertion changes',len(different)==1 and isinstance(old_ast.body[different[0]],ast.Assert) and isinstance(new_ast.body[different[0]],ast.Assert),different)
limits=next(ast.literal_eval(n.value) for n in new_ast.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='limits' for t in n.targets))
old_limits=next(ast.literal_eval(n.value) for n in old_ast.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='limits' for t in n.targets))
check('Current limits exact before/after',limits==old_limits,limits)
expected={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}
check('Current bounded wall120 CPU60 profile',limits==expected)
historical={**limits,'wall_seconds':60}
check('Whole historical original limits match wall60',first['limits']==historical,first['limits'])
check('Whole historical review limits match wall60',review['resource_limits']==historical,review['resource_limits'])
check('Historical records agree exactly',review['resource_limits']==first['limits'])
check('Original failed comparison is false on saved data',review['resource_limits']!=limits)
check('Corrected chained data comparison is true',review['resource_limits']==first['limits']==historical)
check('Historical no-cost-reset guard true',review['cost_reset'] is False)
check('Full stage engine remains byte-exact',old[old.index('current_charge=Decimal(0)'):]==new[new.index('current_charge=Decimal(0)'):])
check('Current wall wait is120','wall=Decimal(120)' in new)
check('CPU rlimit is60/60','resource.setrlimit(resource.RLIMIT_CPU,(60,60))' in new)
check('Exact CPU3 affinity','os.sched_setaffinity(0,{3})' in new)
check('Pin helper and complete static guard unchanged',old[old.index('def pin('):old.index("assert authority['native_enabled']")]==new[new.index('def pin('):new.index("assert authority['native_enabled']")])
check('Current f6 authority unchanged',"authority['fence']==6" in new and "authority['task']['fence']==6" in new)
check('Historical two file-reading paths remain explicit',"failed_first=json.loads((root/'reference/FailedFirstAttempt/LEAN_VERIFICATION.json').read_text())" in new and "failed_review=json.loads((root/'reference/FailedFirstAttempt/ROOT_ACTUAL_FAILURE_REVIEW.json').read_text())" in new)
check('Raw historical first failed compile retained',first['status']=='FAILED' and first['native_processes_started']==1 and len(first['stages'])==1 and first['generated_objects']=={})
check('Historical session54770 reviewer retained',review['session']==54770 and review['closed'] is True and review['accepted_objects']==0)
check('Failed assertion boundary matches stderr',before in stderr and 'line 251' in stderr and stderr.endswith('AssertionError\n'))
check('Pre-native failure scope exact stderr',scope['stderr']==stderr)
check('Raw execution terminal matches scope',terminal==scope['execution'],terminal)
check('Failed wrapper produced no native evidence',scope['native_processes_started']==0 and scope['compile_replay_audit_runs']==0 and scope['activation_consumed'] is False and scope['report_created'] is False and scope['log_created'] is False)
check('Assertion precedes activation and process launch',new.index(after)<new.index("with (root/'ACTIVATION_CONSUMED.json').open('x')")<new.index('process=subprocess.Popen'))
check('Current shared ledger unchanged',scope['prior_column_seconds']==delta['column_seconds']=='1628.4228385869926')
check('Only original historical comparison qualified',delta['accepted_objects_unchanged']==126 and delta['runtime_and_standard_unchanged']==1476 and delta['new_native_processes']==0)
check('No source limits or stage-engine relaxation',delta['source_and_audit_unchanged'] is True and delta['current_limits_unchanged'] is True and delta['complete_stage_engine_exact'] is True)
report={'schema':1,'status':'PASS_INDEPENDENT_HISTORICAL_LIMIT_DELTA' if all(r['pass'] for r in records) else 'FAILED','checks':records,'passed':sum(r['pass'] for r in records),'failed':sum(not r['pass'] for r in records),'controller_executions':0,'native_executions':0,'historical_suites_rerun':0,'source_changes':0,'P196':'UNDECIDED'}
(root/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':report['failed']}))
raise SystemExit(0 if report['failed']==0 else 1)
