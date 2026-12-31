from pathlib import Path
import json,re,hashlib
P=Path(__file__).resolve().parent
S=P/'BOneTenElevenOneReturn.lean';A=P/'BOneTenElevenOneReturn.full2.audit.lean';s=S.read_text()
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
assert pin(S)['git_blob']=='040ccadd66c2341e5af5aad599f56813406b9e3d'
assert pin(A)['git_blob']=='4bdecddd67ac918c1ccd59ef0fcfa8975a2e19df'
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s)
parent=Path('/workspace/library-files/p196-root105-six-two-one-peer-repair-5c8c105226cc/dependency_plan.json');old=json.load(parent.open());previous=old['target']['module'];name='P196.Direct196Overflow.BOneTenElevenOneReturn'
graph={k:v for k,v in old['graph'].items() if k!=previous};graph[name]=['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn']
order=[k for k in old['topological_order'] if k!=previous]+[name]
assert len(old['providers'])==124 and len(graph)==125 and set(graph)==set(order)
plan=dict(schema='p196.110111.source-plan.v1',status='SOURCE_ONLY_UNCOMPILED',providers=old['providers'],target=dict(module=name,source=pin(S),audit=pin(A),imports=graph[name],full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1),graph=graph,topological_order=order,accepted_provider_count=124,pending_provider_count=0,node_count=125,standard_runtime_roots=['Lean','Std'],old_provider_table_origin=pin(parent),qualification='The exact old124 provider rows retain their individual historical qualifications. No pending621/335 module is imported.',native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
names=re.findall(r'^theorem (\w+)',s,re.M);assert len(names)==2
headers={n:'theorem '+n+s.split('theorem '+n,1)[1].split(' := by',1)[0] for n in names}
pred=s.split('def OneTenElevenOneEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1].split('\n\ntheorem ',1)[0]
(P/'public_contracts.json').write_text(json.dumps(dict(status=plan['status'],full_public_headers=headers,complete_predicate_body=pred,public_extra_width_premises=0,public_extra_time_premises=0),indent=2,ensure_ascii=False)+'\n')
rows=[]
for p in sorted(P.iterdir()):
 if p.is_file() and p.name not in ['publication_rows.json','remote_publication.json']:
  rows.append(pin(p)|dict(relative_path=p.name,characters=len(p.read_text())))
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(dict(source=pin(S),audit=pin(A),plan=pin(P/'dependency_plan.json'),files=len(rows))))
