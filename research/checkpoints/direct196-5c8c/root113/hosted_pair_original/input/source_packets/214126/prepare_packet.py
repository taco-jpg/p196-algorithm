from pathlib import Path
import hashlib,json,re,itertools
P=Path(__file__).parent;L=Path('/workspace/library-files')
N='BTwoFourteenTwelveSixReturn';ns='Direct196Overflow.'+N;module='P196.'+ns
S=P/(N+'.lean');s=S.read_text()
def pin(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
names=re.findall(r'^theorem (\w+)',s,re.M);preds=re.findall(r'^def (\w+) \(t n : Nat\)',s,re.M)
assert len(names)==2 and len(preds)==2
headers={n:s.split('theorem '+n,1)[1].split(' := by',1)[0] for n in names}
bodies={n:s.split('def '+n+' (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1].split('\n\ntheorem ',1)[0] for n in preds}
preamble=s.split('namespace '+ns+'\n',1)[1].split('\nopen Lean in',1)[0]
audit='import '+module+'\nnamespace '+ns+'\n'+preamble+'\n\n'
for n,h in headers.items():audit+='example'+h+' :=\n  '+n+' t n d can head\n\n'
for n,b in bodies.items():
 audit+='#check ('+n+' : Nat → Nat → (Nat → Nat) → Prop)\n\n'
 audit+='example (t n : Nat) (d : Nat → Nat) :\n    '+n+' t n d = (\n'+b+') := rfl\n\n'
for n in names+preds:audit+='#print axioms '+ns+'.'+n+'\n'
audit+='end '+ns+'\n';A=P/(N+'.full2.audit.lean');A.write_text(audit)
basepath=L/'p196-root107-one-ten-eleven-one-source-5c8c105226cc/dependency_plan.json';base=json.loads(basepath.read_text())
old=base['target']['module'];graph={k:v for k,v in base['graph'].items() if k!=old};order=[x for x in base['topological_order'] if x!=old]
imports=re.findall(r'^import (.+)$',s,re.M);graph[module]=imports;order.append(module)
assert len(base['providers'])==124 and len(graph)==125
pos={x:i for i,x in enumerate(order)};assert set(pos)==set(graph)
assert all(not d.startswith('P196.') or pos[d]<pos[m] for m,deps in graph.items() for d in deps)
plan={'schema':'p196.214126-source-plan.v1','status':'SOURCE_ONLY_UNCOMPILED','providers':base['providers'],'target':{'module':module,'source':pin(S),'audit':pin(A),'imports':imports,'full_theorem_assertions':2,'definition_signatures':2,'definition_body_assertions':2,'axiom_endpoints':[ns+'.'+n for n in names+preds]},'graph':graph,'topological_order':order,'accepted_provider_count':124,'pending_provider_count':0,'node_count':125,'standard_runtime_roots':['Lean','Std'],'provider_table_origin':pin(basepath),'qualification':'Original124 accepted source/object rows and historical authority qualifications remain literal. No pending59514selected or M230 supplier is imported; the older accepted head-one and physical interior/equal balance APIs are reused. The generic176 fourth bound is not reproved or claimed as new.','native_actions':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0}
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
(P/'public_contracts.json').write_text(json.dumps({'status':plan['status'],'full_public_headers':headers,'complete_predicate_bodies':bodies,'public_extra_width_or_time_premises':False,'own_width_conclusions':[8,8],'clock_conclusions':[4,5]},indent=2,ensure_ascii=False)+'\n')
# Exhaustively check the three growing scalar cells using both physical carry directions.
actual=[]
for a,b,c,f in itertools.product(range(2),repeat=4):
 for x in range(19):
  if (x+b)//10!=a or (x+1)%10+(10+a)%10!=7:continue
  l2=(x+1)//10
  for y in range(19):
   if (y+c)//10!=b or (y+l2)%10+(x+b)%10!=6:continue
   l3=(y+l2)//10
   for z in range(19):
    if (z+f)//10!=c or (z+l3)%10+(y+c)%10!=3:continue
    actual.append([a,b,c,f,x,y,z,l2,l3,(z+l3)//10])
expected=[[a,b,c,f,6+9*a,9*b,3+9*c,a,b,c] for a,b,c,f in itertools.product(range(2),repeat=4) if b<=a and b<=c]
assert sorted(actual)==sorted(expected)
ng=[]
for v,expected_x in [(2,1),(14,7),(12,6),(6,3)]:
 rows=[[x,a,b] for x in range(19) for a,b in itertools.product(range(2),repeat=2) if a==(x+0)//10 and 0==(x+b)//10 and v+10*a==2*x+b]
 assert rows==[[expected_x,0,0]];ng.append({'output':v,'all_cells':rows})
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s)
check={'schema':'p196.214126-author-computation.v1','status':'COMPUTATIONAL_SUPPORT_NOT_NATIVE_ACCEPTANCE','growing_scalar_combinations':actual,'all_growing_solutions_match_claimed_family':True,'nongrowing_cells':ng,'same_witness_source_uses':{'head_one_growing':s.count('actual_head_one_growing_predecessor t n'),'nongrowing_four':s.count('actual_nongrowing_four_relation t n')},'source':pin(S),'audit':pin(A),'plan':pin(P/'dependency_plan.json'),'native_actions':0}
(P/'author_checks.json').write_text(json.dumps(check,indent=2)+'\n')
(P/'README.md').write_text('''# SAME214126 to1763 to a growing source

SOURCE_ONLY_UNCOMPILED. P196 remains undecided. Both public theorems assume only the supplied actual canonical row and its stated four coefficients. They impose no extra width or time premise.

Actual1763 has width at least8: width5 reflects7 against3, width6 reflects6 against3, and width7 has odd central3. The accepted head-one theorem gives its SAME growing predecessor. Existing physical balance suppliers derive source10,6+9a,9b,3+9c, with lower ports1,a,b,c and far portsa,b,c,f. The third reverse carry gives b<=c; the existing equal-balance gives b<=a. Source width7 forces c=1 and f=b; width8 forces f=c. All four complete cuts, the full OverflowTail, every column join, widths and clocks are kept.

Actual214126 cannot grow because its second output14 exceeds the accepted bound for head2. Its SAME nongrowing predecessor has four unique cells giving1763 and eight zero carry ports. The entire new1763 history is attached to that SAME predecessor, giving width>=8 and clock>=5. No exclusion of214126 or1763 is asserted.

The original accepted124 suppliers are reused without rebuilding or replaying them. Root95's generic176 fourth<=10 and21413 profile are known; neither is reproved or misapplied to21412 here. The three possible growing source triples1060,10150,10159 remain present in the accepted FwdW3 abstraction. Independent peer and all native gates remain pending.
''')
rows=[pin(p)|{'relative_path':p.name} for p in sorted(P.iterdir()) if p.is_file() and p.name not in ['publication_rows.json','remote_publication.json']]
(P/'publication_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'source':pin(S),'audit':pin(A),'plan':pin(P/'dependency_plan.json'),'payloads':len(rows),'growing_scalar_rows':len(actual)}))
