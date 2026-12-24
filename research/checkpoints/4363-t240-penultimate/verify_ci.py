#!/usr/bin/env python3
"""Source-bound isolated Lean build, official replay, and exact domain export."""
from pathlib import Path
import hashlib,json,os,resource,subprocess,time
ROOT=Path(__file__).resolve().parent
MODS=["T240Spec","Tail","Penult","PenultRelation","PenultFinite","PenultGraph","ThirdRelation","ThirdPhysical"]
EXPECTED={'T240Spec.lean':'5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424',
'Tail.lean':'756eb1c400aff8474caf747589bfe04a1db02c2eff790145932692afebf59499',
'Penult.lean':'eac39be6519bbb4e83d1564a363f8b302eaca5fabed38315176e321dd0394781'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
env=dict(os.environ,LEAN_NUM_THREADS='1')
for name,want in EXPECTED.items():assert sha(ROOT/name)==want,name
before={m+'.lean':sha(ROOT/(m+'.lean')) for m in MODS}
report={'status':'IN_PROGRESS','toolchain':'leanprover/lean4:v4.19.0','sources':before,'builds':[],'replays':[],
'scope':'Isolated source-bound gate; no repository-wide gate, solver, cap or P196 decision.',
'third_source_commits':{'relation':'f3b1fa1159bd9f4f79a9c7f49c3a7d7236e87ae7','physical':'775fc751fdb5b341d7c620158f6c4be342f09fd4'}}
def save():(ROOT/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
def run(args,label):
 t=time.monotonic();log=ROOT/(label+'.log')
 with log.open('w') as out:
  try:
   p=subprocess.run(args,cwd=ROOT,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=limits,timeout=1500)
   code=p.returncode
  except subprocess.TimeoutExpired:code=124
 row={'command':args,'exit_code':code,'seconds':time.monotonic()-t,'log':log.name,'log_sha256':sha(log)}
 print(json.dumps(row),flush=True)
 return row,log.read_text()
save();built=[]
for m in MODS:
 row,log=run(['lake','build',m],'gate-'+m+'-build')
 row['module']=m;row['axiom_audit']=[]
 for line in log.splitlines():
  if 'depends on axioms:' in line:
   names=[x.strip() for x in line.split('depends on axioms:',1)[1].strip().strip('[]').split(',') if x.strip()]
   if not set(names)<={'propext','Classical.choice','Quot.sound'}:row['axiom_error']=names
   row['axiom_audit'].append(line)
  elif 'does not depend on any axioms' in line:row['axiom_audit'].append(line)
 row['accepted']=row['exit_code']==0 and 'sorryAx' not in log and 'error:' not in log and 'axiom_error' not in row and bool(row['axiom_audit'])
 if row['exit_code']!=0:print(log,flush=True)
 report['builds'].append(row);save()
 if row['accepted']:built.append(m)
checker=ROOT/'_checker/.lake/build/bin/lean4checker'
assert checker.is_file()
replayed=[]
for m in built:
 row,_=run(['lake','env',str(checker),m],'gate-'+m+'-replay')
 row['module']=m;report['replays'].append(row);save()
 if row['exit_code']==0:
  replayed.append(m)
  report.setdefault('objects',{})[m+'.olean']=sha(ROOT/'.lake/build/lib/lean'/(m+'.olean'))
  save()
if 'PenultGraph' in replayed:
 p=subprocess.run(['lake','env','lean','--run','ExportDomains.lean'],cwd=ROOT,env=env,capture_output=True,text=True,timeout=120,preexec_fn=limits)
 assert p.returncode==0,p.stderr
 domains=json.loads(p.stdout);assert len(domains)==12 and sum(map(len,domains))==28
 (ROOT/'domains.json').write_text(json.dumps(domains,indent=2)+'\n')
 report.update(domains_sha256=sha(ROOT/'domains.json'),export_source_sha256=sha(ROOT/'ExportDomains.lean'))
assert before=={m+'.lean':sha(ROOT/(m+'.lean')) for m in MODS}
report.update(status='PASS' if replayed==MODS else 'PARTIAL',accepted_modules=replayed,checker_sha256=sha(checker),script_sha256=sha(Path(__file__)))
save()
print('VERIFICATION_JSON='+json.dumps(report,sort_keys=True),flush=True)
if 'PenultGraph' in replayed:print('DOMAINS_JSON='+json.dumps(domains),flush=True)
assert replayed==MODS,report['status']
print('ALL TARGETED BUILDS AND OFFICIAL REPLAYS PASSED',flush=True)
