#!/usr/bin/env python3
"""Exact preparation for one new sharper711/153 bounds; no native actions."""
from pathlib import Path
import hashlib,json,os,re
W=Path(__file__).resolve().parent;R=W/'stage'
S=Path('/workspace/library-files/p196-root95-seven-eleven-tightening-repair-v2-5c8c105226cc')
A=W.parent/'root95-strong69-native-v1'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def pin(p):return dict(path=str(p),**dig(Path(p).read_bytes()))
def copy(src,dst,want):
 src=Path(src);b=src.read_bytes();assert dig(b)==norm(want) and not src.is_symlink()
 dst.parent.mkdir(parents=True,exist_ok=True)
 if not dst.exists():
  try:os.link(src,dst)
  except OSError:dst.write_bytes(b)
 assert dig(dst.read_bytes())==norm(want)
def js(p,x):
 b=(json.dumps(x,indent=2)+'\n').encode()
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
assert not (W/'manifest.json').exists() and not (R/'attempts').exists()
plan=json.loads((S/'dependency_plan.json').read_bytes());old=json.loads((A/'input/dependency_plan.json').read_bytes());accepted=json.loads((A/'stage/attempts/BSixNineThirdImprovement/attempt01/outcome.json').read_bytes())
assert plan['provider_count']==128 and plan['standard_runtime_roots']==['Lean','Std']
assert plan['source']['git_blob']=='4aaf70d90654038140b740848e44e0e51a48daff'
assert plan['audit']['git_blob']=='cd58cf583f435f4c82b8f05377aa49e5603b26c7'
assert {k:v for k,v in plan['providers'].items() if k!=old['module']}==old['providers']
assert accepted['status']=='SCOPED_RESEARCH_ACCEPTANCE' and accepted['all_actions']==4
assert plan['providers'][old['module']]['source']==accepted['source'] and plan['providers'][old['module']]['object']==accepted['object']
copy(S/'dependency_plan.json',W/'input/dependency_plan.json',pin(S/'dependency_plan.json'))
copy(A/'input/dependency_plan.json',W/'input/inherited_plan.json',plan['inherited_provider_plan'])
op=A/'stage/attempts/BSixNineThirdImprovement/attempt01/outcome.json'
copy(op,W/'input/accepted_strong69_outcome.json',plan['accepted_new_supplier_outcome'])
for name in ['runtime_report.json','runtime_manifest.json']:copy(A/'input'/name,W/'input'/name,pin(A/'input'/name))
ready=set();records=[]
for n in plan['topological_order']:
 p=plan['providers'][n];assert all(d in ready or d in ('Lean','Std') for d in p['imports']);ready.add(n)
 row={'module':n,'imports':p['imports']}
 for kind in ('source','object'):
  dst=R/('sources' if kind=='source' else 'lib')/(n.replace('.','/')+('.lean' if kind=='source' else '.olean'))
  copy(p[kind]['path'],dst,p[kind]);row[kind]=pin(dst)
 assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',Path(row['source']['path']).read_text(),re.M)==p['imports']
 records.append(row)
n=plan['module'];src=R/'sources'/(n.replace('.','/')+'.lean');audit=W/'audit.lean'
copy(plan['source']['path'],src,plan['source']);copy(plan['audit']['path'],audit,plan['audit'])
copy(A/'reference_gate_utility.py',W/'reference_gate_utility.py',pin(A/'reference_gate_utility.py'))
assert pin(W/'reference_gate_utility.py')['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
oldc=json.loads((A/'config.json').read_bytes());rt=json.loads((W/'input/runtime_report.json').read_bytes())
assert rt['status']=='PASS' and len(rt['checks'])==4617 and all(c['passed'] for c in rt['checks']) and not rt['failed']
for k in ('compiler','checker'):assert pin(Path(oldc[k]['path']))==oldc[k]
ns=n.removeprefix('P196.');ends=[ns+'.'+x for x in ['actual_sixteen_thirteen_eighteen_impossible','actual_seven_eleven_third_le_twelve','actual_fifteen_three_third_le_six']]
for p in (src,audit):assert re.findall(r'^#print axioms (.+)$',p.read_text(),re.M)==ends
assert re.findall(r'^theorem (\w+)',src.read_text(),re.M)==['actual_sixteen_thirteen_eighteen_impossible','actual_seven_eleven_third_le_twelve','actual_fifteen_three_third_le_six']
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',src.read_text())
config=dict(schema='p196.seven-eleven-tightening.exact-native-contract.v1',status='PREPARED_UNEXECUTED',module=n,source=pin(src),audit=pin(audit),endpoints=ends,provider_count=128,providers=records,source_plan=pin(W/'input/dependency_plan.json'),runtime_report=pin(W/'input/runtime_report.json'),compiler=oldc['compiler'],checker=oldc['checker'],toolchain=oldc['toolchain'],standard_runtime_roots=['Lean','Std'],utility=pin(W/'reference_gate_utility.py'),full_theorems=3,predicates=0,allowed_axioms=oldc['allowed_axioms'],seconds_per_action=1200,address_space_bytes=8589934592,threads=1,execution_owner='/root',source_author='/root',independent_source_peer='PENDING_BEFORE_SEAL',accepted_dependency_compilation=False,accepted_dependency_replay=False,p196_status='UNDECIDED')
js(W/'config.json',config)
runner=(A/'run.py').read_text()
changes=[('Root-only new strong69 proof','Root-only new sharper711/153 bounds'),("C['provider_count']==127 and C['full_theorems']==3","C['provider_count']==128 and C['full_theorems']==3"),('p196.strong69.native.v1','p196.seven-eleven-tightening.native.v1'),('full_theorem_assertions=3,predicate_signatures=0,axiom_endpoint_count=3,provider_count=127','full_theorem_assertions=3,predicate_signatures=0,axiom_endpoint_count=3,provider_count=128'),('targets=[name],full_theorem_assertions=3','targets=[name],full_theorem_assertions=3')]
for before,after in changes:
 assert runner.count(before)==1,before
 runner=runner.replace(before,after)
p=W/'run.py'
if p.exists():assert p.read_text()==runner
else:p.write_text(runner)
original=(A/'run.py').read_text();start=" text=action('strict-build'";end=" assert pin(obj)==receipt['object'];inputs(True)"
assert runner[runner.index(start):runner.index(end)]==original[original.index(start):original.index(end)]
js(W/'preparation.json',dict(status='PASS_PREPARED_NO_NATIVE',provider_count=128,p196_nodes=129,full_theorems=3,source=pin(src),audit=pin(audit),config=pin(W/'config.json'),original_runner=pin(A/'run.py'),selected_runner=pin(W/'run.py'),literal_gate_body=True,runner_replacements=changes,new_native_actions=0,accepted_rebuilds=0,accepted_replays=0))
print(json.dumps({'status':'PASS_PREPARED_NO_NATIVE','providers':128,'config':pin(W/'config.json'),'runner':pin(W/'run.py')}))
