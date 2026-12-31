from pathlib import Path
import json,hashlib,re
P=Path(__file__).resolve().parent
S=P/'BThreeThreeFiveObstruction.lean';A=P/'BThreeThreeFiveObstruction.full5.audit.lean'
source=''.join(p.read_text() for p in sorted((P/'parts').glob('*.lean.txt')))
names=re.findall(r'^theorem (\w+)',source,re.M)
assert names==['actual_three_two_eight_impossible','actual_six_four_seventeen_impossible','actual_three_three_five_impossible','actual_six_six_eleven_impossible','actual_twelve_thirteen_three_impossible']
ns='Direct196Overflow.BThreeThreeFiveObstruction'
prints=''.join('#print axioms '+ns+'.'+n+'\n' for n in names)
source+='\n'+prints+'end '+ns+'\n'
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',source)
S.write_text(source)
audit='import P196.Direct196Overflow.BThreeThreeFiveObstruction\nnamespace '+ns+'\n'
audit+=source.split('namespace '+ns+'\n',1)[1].split('open Lean in',1)[0]
headers={}
for n in names:
 h='theorem '+n+source.split('theorem '+n,1)[1].split(' := by',1)[0]
 headers[n]=h
 audit+=h.replace('theorem '+n,'example',1)+' :=\n  '+n+' t n d can head\n\n'
audit+=prints+'end '+ns+'\n';A.write_text(audit)
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
parent=Path('/workspace/library-files/p196-root105-six-two-one-peer-repair-5c8c105226cc/dependency_plan.json')
old=json.loads(parent.read_text());pname=old['target']['module'];name='P196.Direct196Overflow.BThreeThreeFiveObstruction'
graph=dict(old['graph']);graph[name]=['Lean',pname]
plan=dict(schema='p196.three-three-five.source-dependency-plan.v1',status='SOURCE_ONLY_UNCOMPILED_PENDING_621_PARENT',accepted_providers=old['providers'],pending_providers={pname:old['target']},target=dict(module=name,source=pin(S),audit=pin(A),imports=graph[name],full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0),graph=graph,topological_order=old['topological_order']+[name],accepted_provider_count=124,pending_provider_count=1,total_predecessors=125,node_count=126,standard_runtime_roots=['Lean','Std'],parent_source_plan=pin(parent),qualification='The pending621 parent must acquire actual native acceptance before this candidate can run; its source repair must be bound explicitly if it changes. All old124 provider rows stay literal.',native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0)
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
(P/'public_contracts.json').write_text(json.dumps(dict(status=plan['status'],full_public_headers=headers),indent=2,ensure_ascii=False)+'\n')
rows=[]
for p in sorted(P.rglob('*')):
 if p.is_file() and p.name not in ['publication_rows.json','remote_publication.json']:
  rows.append(pin(p)|dict(relative_path=str(p.relative_to(P)),characters=len(p.read_text())))
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(dict(source=pin(S),audit=pin(A),plan=pin(P/'dependency_plan.json'),files=len(rows))))
