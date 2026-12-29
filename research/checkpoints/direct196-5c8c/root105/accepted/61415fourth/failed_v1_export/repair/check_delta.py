"""Read-only exact one-line proof repair check; no Lean or checker execution."""
from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent
r=json.loads((D/'repair.json').read_bytes());old=(D/'original_source.lean').read_text();new=(D/'BSixFourteenFifteenFourth.lean').read_text()
checks=[]
def check(v,n):
 checks.append(dict(check=n,passed=bool(v)))
 if not v:raise RuntimeError(n)
def identity(p):
 b=p.read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
check(identity(D/'original_source.lean')==norm(r['original_source']),'whole original source identity')
check(identity(D/'BSixFourteenFifteenFourth.lean')==norm(r['selected_source']),'whole selected source identity')
check(identity(D/'BSixFourteenFifteenFourth.full6.audit.lean')==norm(r['unchanged_audit']),'whole original audit identity')
check(old.count(r['old_block'])==1 and new.count(r['new_block'])==1,'unique old and new proof blocks')
check(old.replace(r['old_block'],r['new_block'],1)==new,'whole forward replacement')
check(new.replace(r['new_block'],r['old_block'],1)==old,'whole inverse replacement')
check(len(old.encode())-len(new.encode())==r['deleted_bytes']==48,'exact48-byte deletion')
check(r['old_block'].replace('    simp only [SevenColumn.carry] at reverseNow\n','')==r['new_block'],'only redundant simplifier removed')
contracts=json.loads((D/'public_contracts.json').read_bytes())
for name,header in contracts['theorem_headers'].items():
 check(old.count(header)==new.count(header)==1,'literal complete public header '+name)
for name,body in contracts['predicate_bodies'].items():
 check(old.count(body)==new.count(body)==1,'literal complete predicate body '+name)
check(len(contracts['theorem_headers'])==6 and len(contracts['predicate_bodies'])==2,'full6/two-predicate inventory')
for pattern,label in ((r'^import .+$','imports'),(r'^set_option .+$','options'),(r'^namespace .+$','namespace'),(r'^#print axioms .+$','source axiom commands')):
 check(re.findall(pattern,old,re.M)==re.findall(pattern,new,re.M),'literal '+label)
check(not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',new),'no proof admission added')
o=json.loads((D/'failed_v1/outcome.json').read_bytes());a=json.loads((D/'failed_v1/strict-build.json').read_bytes());log=(D/'failed_v1/strict-build.log').read_bytes()
for name,record in r['failed_attempt'].items():check(identity(D/'failed_v1'/name)==norm(record),'whole failed '+name+' retained')
check(o['status']=='FAILED_PRESERVED' and o['actions']==[a],'one actual failed action retained')
check(a['status']=='failed' and a['exit_code']==1 and a['wall_timeout'] is False,'measured EXIT1 is not acceptance')
check(hashlib.sha256(log).hexdigest()==a['log_sha256']=='9d36d42fc62dbe098813bb7b753a823d708f2382c228d86f93ac46764b5413be','original log exact')
check('error: simp made no progress' in log.decode() and log.decode().count('error:')==1,'sole measured source diagnostic')
check(r['new_native_actions']==0,'no native repair test claimed')
report=dict(schema='p196.61415fourth.one-line-delta-check.v2',status='PASS_STATIC_DELTA_NATIVE_PENDING',passed=len(checks),failed=0,checks=checks,source=identity(D/'BSixFourteenFifteenFourth.lean'),audit=identity(D/'BSixFourteenFifteenFourth.full6.audit.lean'),native_actions=0)
(D/'checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='checks'},indent=2))
