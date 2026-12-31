#!/usr/bin/env python3
"""Record exact inherited acceptance closure for the sharper711 and153 bounds."""
from pathlib import Path
import hashlib,json,re
S=Path(__file__).resolve().parent
P=Path('/workspace/library-files/p196-root95-strong69-source-5c8c105226cc/dependency_plan.json')
A=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-strong69-native-v1')
def pin(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def js(p,x):
 b=(json.dumps(x,indent=2)+'\n').encode()
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
old=json.loads(P.read_bytes());assert pin(P)['git_blob']=='418ddbf72fa2931b0adc37493eb260c9ff513def'
op=A/'stage/attempts/BSixNineThirdImprovement/attempt01/outcome.json';q=json.loads(op.read_bytes())
assert pin(op)['git_blob']=='c9ce5a673f37788feebcdaa3a8759733622dbfcd'
assert q['status']=='SCOPED_RESEARCH_ACCEPTANCE' and q['all_actions']==4
assert [a['name'] for a in q['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
for a in q['actions']:
 assert a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout']
 assert a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1'
 assert pin(Path(a['log']))['sha256']==a['log_sha256']
for kind in ('source','audit','object'):assert pin(Path(q[kind]['path']))==q[kind]
providers=dict(old['providers']);n=old['module'];assert n not in providers
providers[n]={'module':n,'imports':old['imports'],'source':q['source'],'object':q['object'],'authority':{'kind':'SCOPED_RESEARCH_FOUR_GATE_ACCEPTANCE','outcome':pin(op),'registry':pin(A/'stage/accepted.json'),'completion':pin(A/'stage/completion.json'),'source_plan':pin(P)},'location_origin':'Root95_exact_new_acceptance'}
target='P196.Direct196Overflow.BSevenElevenTightening';src=S/'BSevenElevenTightening.lean';audit=S/'BSevenElevenTightening.full3.audit.lean'
assert re.findall(r'^import (.+)$',src.read_text(),re.M)==['Lean',n]
order=old['topological_order']+[n];ready=set();standard=set()
for module in order:
 for dep in providers[module]['imports']:
  if dep.startswith('P196.'):assert dep in ready
  else:standard.add(dep)
 ready.add(module)
assert len(ready)==len(providers)==128 and standard=={'Lean','Std'}
plan={'schema':'p196.seven-eleven-tightening.source-dependencies.v1','status':'SOURCE_ONLY_UNCOMPILED','module':target,'source':pin(src),'audit':pin(audit),'imports':['Lean',n],'standard_runtime_roots':['Lean','Std'],'provider_count':128,'p196_graph_nodes':129,'providers':providers,'topological_order':order,'full_theorem_assertions':3,'predicate_signatures':0,'axiom_endpoints':3,'inherited_provider_plan':pin(P),'accepted_new_supplier_outcome':pin(op),'native_actions':0,'accepted_dependency_replays':0}
js(S/'dependency_plan.json',plan)
print(json.dumps({'plan':pin(S/'dependency_plan.json'),'provider_count':128,'native_actions':0}))
