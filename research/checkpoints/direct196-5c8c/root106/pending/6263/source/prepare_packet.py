from pathlib import Path
import json,re,hashlib
P=Path(__file__).resolve().parent
S=P/'BSixTwoSixThreeObstruction.lean';s=S.read_text();ns='Direct196Overflow.BSixTwoSixThreeObstruction'
opens=s.split('namespace '+ns+'\n',1)[1].split('open Lean in',1)[0]
audit='import P196.Direct196Overflow.BSixTwoSixThreeObstruction\nnamespace '+ns+'\n'+opens
headers={}
for n in re.findall(r'^theorem (\w+)',s,re.M):
 h='theorem '+n+s.split('theorem '+n,1)[1].split(' := by',1)[0];headers[n]=h
 audit+=h.replace('theorem '+n,'example',1)+' :=\n  '+n+' t n d room can head\n\n'
audit+=''.join('#print axioms '+ns+'.'+n+'\n' for n in headers)+'end '+ns+'\n'
A=P/'BSixTwoSixThreeObstruction.full3.audit.lean';A.write_text(audit)
def pin(f):
 b=f.read_bytes();return dict(path=str(f),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
parent=Path('/workspace/library-files/p196-root105-six-two-one-peer-repair-5c8c105226cc/dependency_plan.json');old=json.load(parent.open());name='P196.Direct196Overflow.BSixTwoSixThreeObstruction';pn=old['target']['module'];graph=dict(old['graph']);graph[name]=['Lean',pn]
assert 'P196.Actual196TwoFourteenOuterLastRows' in old['providers']
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s)
plan=dict(schema='p196.6263.source-plan.v1',status='SOURCE_ONLY_UNCOMPILED_PENDING_621',accepted_providers=old['providers'],pending_providers={pn:old['target']},target=dict(module=name,source=pin(S),audit=pin(A),imports=graph[name],full_theorem_assertions=3,definition_signatures=0,definition_body_assertions=0),graph=graph,topological_order=old['topological_order']+[name],accepted_provider_count=124,pending_provider_count=1,total_predecessors=125,node_count=126,parent_source_plan=pin(parent),native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,qualification='All original124 provider rows stay literal. The single pending621 source must acquire actual native acceptance before this target runs.')
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
(P/'public_contracts.json').write_text(json.dumps(dict(status=plan['status'],headers=headers),indent=2,ensure_ascii=False)+'\n')
rows=[]
for p in sorted(P.iterdir()):
 if p.is_file() and p.name not in ['publication_rows.json','remote_publication.json']:
  rows.append(pin(p)|dict(relative_path=p.name,characters=len(p.read_text())))
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(dict(source=pin(S),audit=pin(A),plan=pin(P/'dependency_plan.json'),files=len(rows))))
