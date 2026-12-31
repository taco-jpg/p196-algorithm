from pathlib import Path
import json,re,hashlib
P=Path(__file__).parent;L=Path('/workspace/library-files')
N='BFiveNineFiveFourteenReturn';namespace='Direct196Overflow.'+N;module='P196.'+namespace
S=P/(N+'.lean');s=S.read_text()
def pin(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
names=re.findall(r'^theorem (\w+)',s,re.M);assert len(names)==2
headers={n:s.split('theorem '+n,1)[1].split(' := by',1)[0] for n in names}
predicate='FiveNineFiveFourteenEarlierAt'
body=s.split('def '+predicate+' (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1].split('\n\ntheorem ',1)[0]
preamble=s.split('namespace '+namespace+'\n',1)[1].split('\nopen Lean in',1)[0]
audit='import '+module+'\nnamespace '+namespace+'\n'+preamble+'\n\n'
for name,header in headers.items():audit+='example'+header+' :=\n  '+name+' t n d can head\n\n'
audit+='#check ('+predicate+' : Nat → Nat → (Nat → Nat) → Prop)\n\n'
audit+='example (t n : Nat) (d : Nat → Nat) :\n    '+predicate+' t n d = (\n'+body+') := rfl\n\n'
for name in names+[predicate]:audit+='#print axioms '+namespace+'.'+name+'\n'
audit+='end '+namespace+'\n'
A=P/(N+'.full2.audit.lean');A.write_text(audit)
basepath=L/'p196-root107-one-ten-eleven-one-source-5c8c105226cc/dependency_plan.json';base=json.loads(basepath.read_text())
previous=base['target']['module'];graph={k:v for k,v in base['graph'].items() if k!=previous};order=[x for x in base['topological_order'] if x!=previous]
imports=re.findall(r'^import (.+)$',s,re.M);graph[module]=imports;order.append(module)
assert len(base['providers'])==124 and len(graph)==125 and set(graph)==set(order)
pos={k:i for i,k in enumerate(order)};assert all(not d.startswith('P196.') or pos[d]<pos[k] for k,deps in graph.items() for d in deps)
plan={'schema':'p196.59514-source-plan.v1','status':'SOURCE_ONLY_UNCOMPILED','providers':base['providers'],'target':{'module':module,'source':pin(S),'audit':pin(A),'imports':imports,'full_theorem_assertions':2,'definition_signatures':1,'definition_body_assertions':1,'axiom_endpoints':[namespace+'.'+n for n in names+[predicate]]},'graph':graph,'topological_order':order,'accepted_provider_count':124,'pending_provider_count':0,'node_count':125,'standard_runtime_roots':['Lean','Std'],'old_provider_table_origin':pin(basepath),'qualification':'Exact old124 provider rows retain their historical native qualifications. No pending621/335/338/110111 source is imported or accepted here.','native_actions':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0}
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
(P/'public_contracts.json').write_text(json.dumps({'status':plan['status'],'full_public_headers':headers,'complete_predicate_body':body,'public_width_premise':False,'public_time_premise':False,'own_width_conclusion':7,'branch_parameter':'a is a bit; a0 is291216, a1 is214126; the same a occurs in all physical ports and cuts'},indent=2,ensure_ascii=False)+'\n')
(P/'README.md').write_text('''# Actual59514: both nongrowing source rows

Status SOURCE_ONLY_UNCOMPILED; P196 remains undecided. This is a full incoming-history interface, not a59514 exclusion.

Growing59514 has source first14, second4+9a and third1+9b by two accepted interior balances. The fourth output is at most11 by the accepted output bound, contradicting14. Nongrowth therefore applies on the actual canonical predecessor. The neutral-nine second cell retains both possibilities:291216 with lower0011/far1111, or214126 with lower0110/far1101. One bit a selects the entire same-row head, ports and four cuts; the full NoOverflow trace and every output column remain.

The two public interfaces add no width or time premise. Actualwidth at least3 is inherited; widths3..6 are excluded using center9 parity and reflected9/5/14 inequalities. This supplies ownwidth at least7. The predecessor has the same width and clockt-1. All existing scalar and inverse proofs are reused through accepted public interfaces or exact official private-name references.

The branch connects to the pending1018119 interface behind the surviving3779/6267 chain, but has no dependency on those pending sources. Neither291216 nor214126 is excluded here. Existing29127 cannot be used for291216. Further1763 reductions remain a preliminary continuation and are not included as established results.
''')
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s)
rows=[]
for f in sorted(P.iterdir()):
 if f.is_file() and f.name not in ['publication_rows.json','remote_publication.json']:rows.append(pin(f)|{'relative_path':f.name})
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'source':pin(S),'audit':pin(A),'plan':pin(P/'dependency_plan.json'),'payload_count':len(rows)}))
