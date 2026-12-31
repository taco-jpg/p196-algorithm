from pathlib import Path
import json,re,hashlib
P=Path(__file__).parent
L=Path('/workspace/library-files')
S=P/'BSixTwoSixSevenReturn.lean';s=S.read_text()
def pin(p):
    b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
namespace='Direct196Overflow.BSixTwoSixSevenReturn';module='P196.'+namespace
names=re.findall(r'^theorem (\w+)',s,re.M)
assert names==['previous_three_one_three_three','previous_six_two_six_seven','actual_six_two_six_seven_width']
headers={n:s.split('theorem '+n,1)[1].split(' := by',1)[0] for n in names}
preds={}
for n in ['ThreeOneThreeThreeEarlierAt','SixTwoSixSevenEarlierAt']:
    body=s.split('def '+n+' (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1]
    preds[n]=re.split(r'\n\n(?:def|theorem) ',body,1)[0]
preamble=s.split('namespace '+namespace+'\n',1)[1].split('\nopen Lean in',1)[0]
audit='import '+module+'\nnamespace '+namespace+'\n'+preamble+'\n\n'
for n,h in headers.items():audit+='example'+h+' :=\n  '+n+' t n d room can head\n\n'
for n,b in preds.items():
    audit+='#check ('+n+' : Nat → Nat → (Nat → Nat) → Prop)\n\n'
    audit+='example (t n : Nat) (d : Nat → Nat) :\n    '+n+' t n d = (\n'+b+') := rfl\n\n'
for n in names+list(preds):audit+='#print axioms '+namespace+'.'+n+'\n'
audit+='end '+namespace+'\n'
A=P/'BSixTwoSixSevenReturn.full3.audit.lean';A.write_text(audit)
basepath=L/'p196-root107-one-ten-eleven-one-source-5c8c105226cc/dependency_plan.json';base=json.loads(basepath.read_text())
old621path=L/'p196-root105-six-two-one-peer-repair-5c8c105226cc/dependency_plan.json';old621=json.loads(old621path.read_text())
target621=dict(old621['target'])
target621['source']=pin(L/'p196-root107-six-two-one-native-repair-5c8c105226cc/BSixTwoOneObstruction.lean')
target621['audit']=pin(L/'p196-root107-six-two-one-native-repair-5c8c105226cc/BSixTwoOneObstruction.full4.audit.lean')
target621['source_repair_join']={'original_target_source':old621['target']['source'],'repair_record':pin(L/'p196-root107-six-two-one-native-repair-5c8c105226cc/repair_record.json'),'native_status':'PENDING_NOT_ACCEPTED','unchanged_full4_audit':True}
assert base['providers']==old621['providers']
pending={target621['module']:target621,base['target']['module']:base['target']};accepted=base['providers']
graph={k:v for k,v in base['graph'].items() if k!=base['target']['module']};order=[k for k in base['topological_order'] if k!=base['target']['module']]
for k,v in pending.items():graph[k]=v['imports'];order.append(k)
imports=re.findall(r'^import (.+)$',s,re.M);graph[module]=imports;order.append(module)
assert len(accepted)==124 and len(pending)==2 and len(graph)==127 and len(set(order))==127
pos={k:i for i,k in enumerate(order)}
assert all(not d.startswith('P196.') or pos[d]<pos[k] for k,deps in graph.items() for d in deps)
plan={'schema':'p196.6267-source-dependency-plan.v1','status':'SOURCE_ONLY_UNCOMPILED_PENDING_621_AND_110111','accepted_providers':accepted,'pending_providers':pending,'target':{'module':module,'source':pin(S),'audit':pin(A),'imports':imports,'full_theorem_assertions':3,'definition_signatures':2,'definition_body_assertions':2,'axiom_endpoints':[namespace+'.'+n for n in names+list(preds)]},'graph':graph,'topological_order':order,'accepted_provider_count':124,'pending_provider_count':2,'total_predecessors':126,'node_count':127,'standard_runtime_roots':['Lean','Std'],'old124_origin':pin(basepath),'qualification':'All124 accepted rows are literal. Two source-only parents are pending. Original621 c3 plan is not edited: its +99B normalization source has an explicit additive join here, no fabricated object or acceptance. No pending335/338/6263 dependency is needed.','native_actions':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0}
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
(P/'public_contracts.json').write_text(json.dumps({'status':plan['status'],'full_public_headers':headers,'complete_predicate_bodies':preds,'nested_history_identity':'The same selected r/R carries the full existing predecessor predicate in each existential. No independently selected row replaces that r/R.','own_width_premise':5,'new_width_conclusion':10},indent=2,ensure_ascii=False)+'\n')
(P/'README.md').write_text('''# Actual6267 surviving-source history

Status: SOURCE_ONLY_UNCOMPILED_PENDING_621_AND_110111. P196 remains undecided.

The full actual chain is6267 -> NG3133 -> NG110111 -> G1018119. Both new nongrowing steps retain the same selected canonical predecessor, exact clock, width, every output column, all eight physical carries, four cuts and the complete NoOverflow trace. The existing110111 predicate is included on that same row. It supplies width10; the two current rows have the same nongrowing width. The entrance premise is ownwidth at least5, without an added time premise.

This source does not exclude6267. It records the remaining3779 a0/f1 branch for continuation. The separate pending6263 exclusion handles f0. No accepted supplier was rebuilt or independently reproved. The exact old124 provider rows are inherited;621 and110111 remain pending until actual native acceptance joins exist.
''')
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s)
rows=[]
for f in sorted(P.iterdir()):
    if f.is_file() and f.name not in ['publication_rows.json','remote_publication.json']:rows.append(pin(f)|{'relative_path':f.name})
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'source':pin(S),'audit':pin(A),'plan':pin(P/'dependency_plan.json'),'payloads':len(rows),'native':False}))
