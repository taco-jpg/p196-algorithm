#!/usr/bin/env python3
"""Pure preparation for three new actual-history theorems; no native call."""
from pathlib import Path
import hashlib,json,os,re
W=Path(__file__).resolve().parent
S=Path('/workspace/library-files/p196-root95-strong69-source-5c8c105226cc')
E=Path('/workspace/library-files/p196-root94-extra-provider-recovery-5c8c105226cc')
B=Path('/workspace/library-files/p196-root94-provider-recovery-5c8c105226cc')
T=Path('/workspace/library-files/p196-root94-runtime-recovery-5c8c105226cc')
R=W/'stage'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def copy(src,dst,want):
 src=Path(src);b=src.read_bytes();assert dig(b)==normal(want),(str(src),dig(b),want)
 assert src.is_file() and not src.is_symlink()
 dst.parent.mkdir(parents=True,exist_ok=True)
 if not dst.exists():
  try:os.link(src,dst)
  except OSError:dst.write_bytes(b)
 assert dig(dst.read_bytes())==normal(want)
def js(p,x):put(p,(json.dumps(x,indent=2)+'\n').encode())
assert not (W/'manifest.json').exists() and not (R/'attempts').exists()
plan=json.loads((S/'dependency_plan.json').read_bytes())
assert dig((S/'dependency_plan.json').read_bytes())['git_blob']=='418ddbf72fa2931b0adc37493eb260c9ff513def'
assert plan['source']['git_blob']=='5bca1099e9ecfa518945eacda6b46ab6160b03f8'
assert plan['audit']['git_blob']=='4091d90d58ec2d235d038148c7afe645f451a1f5'
assert plan['provider_count']==len(plan['providers'])==127 and plan['standard_runtime_roots']==['Lean','Std']
copy(S/'dependency_plan.json',W/'input/dependency_plan.json',pin(S/'dependency_plan.json'))
metadata=[('portable136.json',E/'portable136.json','92e92c606f888155a28584c97acfeb941ba29aa9'),
 ('priority9_report.json',E/'restoration_report.json','8dab8c17bdc01c43d3908bddc8925b4cbccb5342'),
 ('additional7_report.json',E/'additional7_restoration_report.json','0c3dfcfd47f780eb91f6ab37beb2157b8997237a'),
 ('original120_report.json',B/'stage/restoration_result_001.json','817cfd398c20fed3f061237766cfee5f4357009b'),
 ('runtime_report.json',T/'runtime_recovery_receipt.json','3c34fef95383fd01922d97af39674c895d4b2daa'),
 ('runtime_manifest.json',T/'official/runtime_manifest.json','d392341c9f9b15cef158bac0b339345a934ddbd8')]
for name,origin,git in metadata:
 assert pin(origin)['git_blob']==git;copy(origin,W/'input'/name,pin(origin))
inventory=json.loads((W/'input/portable136.json').read_bytes())
new69='P196.Direct196Overflow.BSixNineThirdBound'
old69=Path(plan['providers'][new69]['authority']['outcome']['path'])
copy(old69,W/'input/accepted69_outcome.json',plan['providers'][new69]['authority']['outcome'])
q=json.loads(old69.read_bytes());assert q['status']=='SCOPED_RESEARCH_ACCEPTANCE' and q['all_actions']==4
assert all(a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout'] for a in q['actions'])
ready=set();records=[]
for n in plan['topological_order']:
 p=plan['providers'][n]
 if n==new69:
  assert normal(p['source'])==normal(q['source']) and normal(p['object'])==normal(q['object'])
 else:assert p==inventory['providers'][n],n
 assert all(d in ready or d in ('Lean','Std') for d in p['imports']),n
 ready.add(n)
 row=dict(module=n,imports=p['imports'])
 for kind in ('source','object'):
  dst=R/('sources' if kind=='source' else 'lib')/(n.replace('.','/')+('.lean' if kind=='source' else '.olean'))
  copy(p[kind]['path'],dst,p[kind]);row[kind]=pin(dst)
 assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',Path(row['source']['path']).read_text(),re.M)==p['imports']
 records.append(row)
name=plan['module'];src=R/'sources'/(name.replace('.','/')+'.lean');audit=W/'audit.lean'
copy(plan['source']['path'],src,plan['source']);copy(plan['audit']['path'],audit,plan['audit'])
utility=W.parent/'root95-sixteen-thirteen-eight-plus-native-recovery-v2/controls/reference_gate_utility.py'
assert pin(utility)['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
copy(utility,W/'reference_gate_utility.py',pin(utility))
rt=json.loads((W/'input/runtime_report.json').read_bytes())
assert rt['status']=='PASS' and len(rt['checks'])==4617 and all(c['passed'] for c in rt['checks']) and not rt['failed']
assert rt['old_runtime36_lean_regular_files']==4605 and rt['old_runtime36_lean_mismatches']==[]
assert rt['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert rt['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
for kind in ('compiler','checker'):assert pin(Path(rt[kind]))['sha256']==rt[kind+'_sha256']
source=src.read_text();aud=audit.read_text();ns=name.removeprefix('P196.')
endpoints=[ns+'.'+n for n in re.findall(r'^theorem (\w+)',source,re.M)]
assert len(endpoints)==3 and re.findall(r'^#print axioms (.+)$',source,re.M)==endpoints
assert re.findall(r'^#print axioms (.+)$',aud,re.M)==endpoints
assert re.findall(r'^#check \(_root_\.([^ ]+) :$',aud,re.M)==endpoints
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',source)
assert not re.findall(r'^def ',source,re.M)
config=dict(schema='p196.strong69.exact-native-contract.v1',status='PREPARED_UNEXECUTED',module=name,
 source=pin(src),audit=pin(audit),endpoints=endpoints,provider_count=127,providers=records,
 source_plan=pin(W/'input/dependency_plan.json'),runtime_report=pin(W/'input/runtime_report.json'),
 compiler=pin(Path(rt['compiler'])),checker=pin(Path(rt['checker'])),toolchain='leanprover/lean4:v4.19.0',
 standard_runtime_roots=['Lean','Std'],utility=pin(W/'reference_gate_utility.py'),full_theorems=3,predicates=0,
 allowed_axioms=['propext','Classical.choice','Quot.sound'],seconds_per_action=1200,address_space_bytes=8589934592,
 threads=1,execution_owner='/root',source_author='/root',independent_source_peer='PENDING_BEFORE_SEAL',
 accepted_dependency_compilation=False,accepted_dependency_replay=False,p196_status='UNDECIDED')
js(W/'config.json',config)
js(W/'preparation.json',dict(status='PASS_PREPARED_NO_NATIVE',providers=127,new_targets=1,full_theorems=3,
 source=pin(src),audit=pin(audit),config=pin(W/'config.json'),new_native_actions=0,accepted_rebuilds=0,accepted_replays=0))
print(json.dumps(dict(status='PASS_PREPARED_NO_NATIVE',config=pin(W/'config.json'),providers=127,new_native_actions=0),indent=2))
