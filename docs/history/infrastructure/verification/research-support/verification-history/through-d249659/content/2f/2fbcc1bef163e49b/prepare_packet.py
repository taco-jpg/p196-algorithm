from pathlib import Path
import hashlib,json,re
P=Path(__file__).parent;L=Path('/workspace/library-files')
N='BTwelveFourTwelveSelectedReturn';namespace='Direct196Overflow.'+N;module='P196.'+namespace
S=P/(N+'.lean');s=S.read_text()
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
names=re.findall(r'^theorem (\w+)',s,re.M);assert len(names)==2
headers={n:s.split('theorem '+n,1)[1].split(' := by',1)[0] for n in names}
pred='TwelveFourTwelveFifteenEarlierAt';body=s.split('def '+pred+' (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1].split('\n\ntheorem ',1)[0]
preamble=s.split('namespace '+namespace+'\n',1)[1].split('\nopen Lean in',1)[0]
audit='import '+module+'\nnamespace '+namespace+'\n'+preamble+'\n\n'
for n,h in headers.items():audit+='example'+h+' :=\n  '+n+' t n f d room fbit can head\n\n'
audit+='#check ('+pred+' : Nat → Nat → (Nat → Nat) → Prop)\n\n'
audit+='example (t n : Nat) (d : Nat → Nat) :\n    '+pred+' t n d = (\n'+body+') := rfl\n\n'
for n in names+[pred]:audit+='#print axioms '+namespace+'.'+n+'\n'
audit+='end '+namespace+'\n';A=P/(N+'.full2.audit.lean');A.write_text(audit)
basepath=L/'p196-root107-six-two-six-seven-return-source-5c8c105226cc/dependency_plan.json';base=json.loads(basepath.read_text())
otherpath=L/'p196-root106-six-two-six-three-source-5c8c105226cc/dependency_plan.json';other=json.loads(otherpath.read_text())
accepted=base['accepted_providers'];assert accepted==other['accepted_providers']
pending=dict(base['pending_providers']);pending[other['target']['module']]=other['target'];pending[base['target']['module']]=base['target']
graph={k:v for k,v in base['graph'].items() if k in accepted};order=[x for x in base['topological_order'] if x in accepted]
for k,v in pending.items():graph[k]=v['imports'];order.append(k)
imports=re.findall(r'^import (.+)$',s,re.M);graph[module]=imports;order.append(module)
assert len(accepted)==124 and len(pending)==4 and len(graph)==129 and len(set(order))==129
pos={k:i for i,k in enumerate(order)};assert all(not d.startswith('P196.') or pos[d]<pos[k] for k,deps in graph.items() for d in deps)
plan={'schema':'p196.12412-selected-source-plan.v1','status':'SOURCE_ONLY_UNCOMPILED_PENDING_621_110111_6263_6267','accepted_providers':accepted,'pending_providers':pending,'target':{'module':module,'source':pin(S),'audit':pin(A),'imports':imports,'full_theorem_assertions':2,'definition_signatures':1,'definition_body_assertions':1,'axiom_endpoints':[namespace+'.'+n for n in names+[pred]]},'graph':graph,'topological_order':order,'accepted_provider_count':124,'pending_provider_count':4,'total_predecessors':128,'node_count':129,'standard_runtime_roots':['Lean','Std'],'parent_plans':[pin(basepath),pin(otherpath)],'qualification':'The old124 accepted rows are literal. Pending621 uses the explicit99-byte normalization join already recorded by6267; the original6263 c3 plan remains frozen, not edited. All four source-only parents need actual acceptance joins; no object or success is inferred.','native_actions':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0}
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
(P/'public_contracts.json').write_text(json.dumps({'status':plan['status'],'full_public_headers':headers,'complete_predicate_body':body,'same_source':True,'own_width_premise':5,'forced_bit':1,'current_width_conclusion':10,'current_clock_conclusion':7},indent=2,ensure_ascii=False)+'\n')
(P/'README.md').write_text('''# Select the3779 source fourth bit

SOURCE_ONLY_UNCOMPILED; P196 remains undecided. The actual[12,4,12,6+9f] source, f<2, ownwidth>=5, has the same nongrowing[6,2,6,3+4f] predecessor. The pending6263 exclusion eliminates f0. For f1, the entire pending6267 history is retained on that same predecessor, giving ownwidth>=10 and time>=7. All eight physical carry ports, four cuts, exact actual rows, widths, full pointwise map and NoOverflow trace remain.

The first public theorem returns f=1 and the whole selected history; the second exposes f=1 and width>=10. No new time premise is imposed. This is designed to refine the actual SAME source already retained in the3779 history, after its other bit has been forced to a0 by the separate1213family exclusion. It does not independently choose a replacement3779 predecessor or prove3779 impossible.

The provider graph consists of the literal old124 accepted providers and four pending621/110111/6263/6267 parents. Existing accepted proofs are reused, not rebuilt or replayed. Actual native acceptance and independent consumer-source review remain required.
''')
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s)
rows=[]
for p in sorted(P.iterdir()):
 if p.is_file() and p.name not in ['publication_rows.json','remote_publication.json']:rows.append(pin(p)|{'relative_path':p.name})
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'source':pin(S),'audit':pin(A),'plan':pin(P/'dependency_plan.json'),'payload_count':len(rows)}))
