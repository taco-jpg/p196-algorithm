from pathlib import Path
import hashlib,json,re
P=Path(__file__).parent;L=Path('/workspace/library-files')
N='BFiveNineFiveFourteenSelectedReturn';namespace='Direct196Overflow.'+N;module='P196.'+namespace
S=P/(N+'.lean');s=S.read_text()
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
names=re.findall(r'^theorem (\w+)',s,re.M);assert len(names)==3
headers={n:s.split('theorem '+n,1)[1].split(' := by',1)[0] for n in names}
pred='FiveNineFiveFourteenSelectedAt';body=s.split('def '+pred+' (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1].split('\n\ntheorem ',1)[0]
preamble=s.split('namespace '+namespace+'\n',1)[1].split('\nopen Lean in',1)[0]
audit='import '+module+'\nnamespace '+namespace+'\n'+preamble+'\n\n'
for n,h in headers.items():
 args='t n d history' if n.startswith('refine_') else 't n d can head'
 audit+='example'+h+' :=\n  '+n+' '+args+'\n\n'
audit+='#check ('+pred+' : Nat → Nat → (Nat → Nat) → Prop)\n\n'
audit+='example (t n : Nat) (d : Nat → Nat) :\n    '+pred+' t n d = (\n'+body+') := rfl\n\n'
for n in names+[pred]:audit+='#print axioms '+namespace+'.'+n+'\n'
audit+='end '+namespace+'\n';A=P/(N+'.full3.audit.lean');A.write_text(audit)
basepath=L/'p196-root108-five-nine-five-fourteen-source-5c8c105226cc/dependency_plan.json';base=json.loads(basepath.read_text())
accepted=base['providers'];pending={base['target']['module']:base['target']};graph=dict(base['graph']);order=list(base['topological_order'])
imports=re.findall(r'^import (.+)$',s,re.M);graph[module]=imports;order.append(module)
assert len(accepted)==124 and len(pending)==1 and len(graph)==126 and len(set(order))==126
plan={'schema':'p196.59514-selected-source-plan.v1','status':'SOURCE_ONLY_UNCOMPILED_PENDING_59514','accepted_providers':accepted,'pending_providers':pending,'target':{'module':module,'source':pin(S),'audit':pin(A),'imports':imports,'full_theorem_assertions':3,'definition_signatures':1,'definition_body_assertions':1,'axiom_endpoints':[namespace+'.'+n for n in names+[pred]]},'graph':graph,'topological_order':order,'accepted_provider_count':124,'pending_provider_count':1,'total_predecessors':125,'node_count':126,'standard_runtime_roots':['Lean','Std'],'parent_plan':pin(basepath),'qualification':'Exact old124 accepted rows are preserved. Only the new59514 return is pending. Existing accepted1416 exclusion and2912 nongrowing source are reused, not reproved.','native_actions':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0}
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
(P/'public_contracts.json').write_text(json.dumps({'status':plan['status'],'full_public_headers':headers,'complete_predicate_body':body,'public_extra_width_premises':0,'public_extra_time_premises':0,'retention':'Complete original existential conjunction retained under same r/R/a; only its first-line indentation is adjusted for grouping parentheses, and a=1 is appended.','existing_accepted_suppliers':['Actual196FourteenSourceNineReturnSlice.two_nine_twelve_nongrowing_source','Actual196FourteenSourceNineReturnSlice.actual_one_four_sixteen_impossible']},indent=2,ensure_ascii=False)+'\n')
(P/'README.md').write_text('''# Select the same59514 source as214126

SOURCE_ONLY_UNCOMPILED_PENDING_59514. P196 remains undecided.

Actual[2,9,12,16] is impossible without an added public width/time premise. The ownwidth-five guard follows from the accepted prefix-width helper. Growing291216 has source[11,7+9a,5+9b] by two existing interior balances; the accepted fourth-output bound gives16<=15. Nongrowth reaches[1,4,16] via the already accepted Slice03.two_nine_twelve_nongrowing_source and is excluded by the already accepted Slice04.actual_one_four_sixteen_impossible. Neither accepted result is reproved.

The second and third public interfaces refine the entire existing59514 history on its SAME r/R/a. The original existential conjunction is retained, with only leading indentation adjusted to add grouping parentheses; a=1 is appended. Hence that same selected row is214126 with the original correlated ports/cuts/trace/maps. The unselected two-arm parent remains intact as a reusable general interface. This does not exclude59514 or214126.

Root95's already accepted M230 proves generic176 fourth<=10 and its complete growing incoming interface; that bound permits the residual1763 row and is not claimed as new work here. The further214126->1763 continuation remains unformalized in this module. Independent review and actual native gates remain pending.
''')
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s)
rows=[]
for p in sorted(P.iterdir()):
 if p.is_file() and p.name not in ['publication_rows.json','remote_publication.json']:rows.append(pin(p)|{'relative_path':p.name})
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'source':pin(S),'audit':pin(A),'plan':pin(P/'dependency_plan.json'),'payload_count':len(rows)}))
