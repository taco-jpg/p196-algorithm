from pathlib import Path
import ast,json,hashlib
root=Path(__file__).resolve().parent
def read(p):return (root/p).read_text()
def fp(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
old=read('candidate/reference/REVIEWED_PREDECESSOR_RUNNER.py');new=read('candidate/verify_three_stages.py')
d=json.loads(read('candidate/CURRENT_IDENTITY_GUARD_DELTA.json'));peer=json.loads(read('candidate/reference/HISTORICAL_LIMIT_PEER.json'))
rows=[]
def check(n,c):rows.append({'name':n,'pass':bool(c)})
check('Exact previously reviewed complete runner',fp(old)==d['before']==peer['candidate']['runner'])
check('Exact new complete runner',fp(new)==d['after'])
check('Exactly two literal operations',len(d['operations'])==2)
work=old
for i,o in enumerate(d['operations']):
 check('Unique before/after literal '+str(i),work.count(o['before'])==1 and new.count(o['after'])==1)
 work=work.replace(o['before'],o['after'],1)
check('Complete two-operation forward join',work==new)
work=new
for o in reversed(d['operations']):work=work.replace(o['after'],o['before'],1)
check('Complete two-operation inverse join',work==old)
a=ast.parse(old);b=ast.parse(new)
differences=[i for i,(x,y) in enumerate(zip(a.body,b.body)) if ast.dump(x,include_attributes=False)!=ast.dump(y,include_attributes=False)]
check('Only two top-level assertions differ',len(a.body)==len(b.body) and len(differences)==2 and all(isinstance(a.body[i],ast.Assert) and isinstance(b.body[i],ast.Assert) for i in differences))
check('Current owner and fence are exactly516/7',"authority['agent']==516 and authority['fence']==7" in new)
check('Task owner and fence are exactly516/7',"authority['task']['agentNumber']==516 and authority['task']['fence']==7" in new)
check('Task active and expiration guards retained',"authority['task']['status']=='active'" in new and "assert authority['task']['expiresAt']>time.time_ns()//1000000" in new)
check('Exact task ID retained',"authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'" in new)
check('Current native-enabled true gate retained',"assert authority['native_enabled'] is True" in new)
check('No historical wall guard change',"assert failed_review['resource_limits']==failed_first['limits']=={**limits,'wall_seconds':60} and failed_review['cost_reset'] is False" in new)
check('Complete engine byte-exact',old[old.index('current_charge=Decimal(0)'):]==new[new.index('current_charge=Decimal(0)'):])
limits=lambda t:next(ast.literal_eval(n.value) for n in t.body if isinstance(n,ast.Assign) and any(isinstance(x,ast.Name) and x.id=='limits' for x in n.targets))
check('Every current resource limit unchanged',limits(a)==limits(b)=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
check('Proposal is explicitly disabled without claim',d['native_enabled'] is False and d['task_claim'] is None)
check('Proposed owner/fence qualified',d['current_agent']==516 and d['proposed_fence']==7 and d['predecessor_agent']==468 and d['predecessor_fence']==6)
check('Conditional activation explicitly requires real claim','official task claim returns agent516 with exactly fence7' in d['condition'])
check('Historical source/runtime/object/ledger preservation explicit',d['all_historical_receipts_unchanged'] is True and d['source_audit_object_runtime_limits_and_ledger_unchanged'] is True)
check('Column ledger retained',d['stage_charge_seconds']=='1628.4228385869926')
check('Prior peer remains native-disabled',peer['native_authority'] is False and peer['native_executions']==0)
report={'schema':1,'status':'PASS_DISABLED_IDENTITY_GUARD_DELTA' if all(x['pass'] for x in rows) else 'FAILED','checks':rows,'passed':sum(x['pass'] for x in rows),'failed':sum(not x['pass'] for x in rows),'old34_suite_rerun':False,'candidate_execution':False,'native_runs':0,'task_claim_queried':False,'native_authority':False,'P196':'UNDECIDED'}
(root/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','passed','failed']}))
raise SystemExit(0 if report['failed']==0 else 1)
