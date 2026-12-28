from pathlib import Path
import ast,hashlib,json
root=Path(__file__).resolve().parent
def text(p):return(root/p).read_text()
def fp(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
old=text('candidate/reference/REVIEWED_PREDECESSOR_RUNNER.py');new=text('candidate/verify_three_stages.py')
delta=json.loads(text('candidate/HISTORICAL_REPLAY_PATH_DELTA.json'))
raw=text('historical/LEAN_VERIFICATION.json');saved=json.loads(raw)
claim=json.loads(text('candidate/CURRENT_CLAIM.json'))
checks=[]
def check(name,condition):checks.append({'name':name,'pass':bool(condition)})
check('Whole predecessor identity',fp(old)==delta['before'])
check('Whole current identity',fp(new)==delta['after'])
check('Single exact declared edit',len(delta['edits'])==1 and delta['edits'][0]['occurrences']==1)
edit=delta['edits'][0]
check('Unique old historical line',old.count(edit['old'])==1)
check('Unique current historical line',new.count(edit['new'])==1)
check('Whole forward equality',old.replace(edit['old'],edit['new'],1)==new)
check('Whole inverse equality',new.replace(edit['new'],edit['old'],1)==old)
check('Exactly39 added bytes',len(new.encode())-len(old.encode())==39)
a=ast.parse(old);b=ast.parse(new)
aa=[x for x in ast.walk(a) if isinstance(x,ast.Assert)];bb=[x for x in ast.walk(b) if isinstance(x,ast.Assert)]
check('Exactly one assertion AST changes',len(aa)==len(bb) and sum(ast.dump(x,include_attributes=False)!=ast.dump(y,include_attributes=False) for x,y in zip(aa,bb))==1)
check('Whole historical receipt exact',fp(raw)==delta['closed_report']['binding'])
replay=saved['stages'][1]
check('Saved official replay is closed successful',replay['stage']=='official_replay' and replay['returncode']==0 and replay['timed_out'] is False)
check('Historical command exact',replay['command']==delta['historical_command'])
runtime=next(n.value.args[0].value for n in a.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='runtime' for t in n.targets))
native=next(n.value.args[0].value for n in a.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='native_runtime' for t in n.targets))
check('Historical original runtime path resolves saved command',replay['command']==[runtime+'/checker/.lake/build/bin/lean4checker','EightSeventeenFourteenMatchedReturn'])
check('Current native checker remains RAM path',delta['current_command_path']==native+'/checker/.lake/build/bin/lean4checker' and "checker=native_runtime/'checker/.lake/build/bin/lean4checker'" in new)
check('Old current-RAM comparison mismatches historical data',replay['command']!=[delta['current_command_path'],'EightSeventeenFourteenMatchedReturn'])
check('Complete current stage engine unchanged',new[new.index('current_charge=Decimal(0)'):]==old[old.index('current_charge=Decimal(0)'):])
check('Current official replay command still uses current checker',"(f'{first+1:02d}_official_replay',name,'official_replay',[str(checker),name],[])" in new)
check('Current wall120 andCPU60 remain exact','wall=Decimal(120)' in new and 'resource.setrlimit(resource.RLIMIT_CPU,(60,60))' in new)
check('Current516/f7 assertions retained',"authority['agent']==516 and authority['fence']==7" in new and "authority['task']['agentNumber']==516 and authority['task']['fence']==7" in new)
check('Published current claim matches516/f7 task',claim['task']['agentNumber']==516 and claim['task']['fence']==7 and claim['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation' and claim['task']['status']=='active')
check('Historical wall guard remains corrected',"failed_review['resource_limits']==failed_first['limits']=={**limits,'wall_seconds':60}" in new)
check('Prior column unchanged',delta['prior_column_seconds']=='1628.4228385869926')
check('Proposal conveys no execution authority',delta['native_authority'] is False and delta['candidate_invocations']==delta['native_runs']==0)
report={'schema':1,'status':'PASS_INDEPENDENT_ONE_LINE_HISTORICAL_REPLAY_REPAIR' if all(c['pass'] for c in checks) else 'FAILED','checks':checks,'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),'historical34_suite_rerun':False,'prior22_suite_rerun':False,'candidate_executions':0,'native_runs':0,'native_authority':False}
(root/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','passed','failed']}))
raise SystemExit(0 if report['failed']==0 else 1)
