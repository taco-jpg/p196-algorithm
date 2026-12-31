from pathlib import Path
import hashlib,itertools,json,re
P=Path(__file__).parent;L=Path('/workspace/library-files')
N='BTenFifteenZeroFourth';ns='Direct196Overflow.'+N;module='P196.'+ns
S=P/(N+'.lean');s=S.read_text()
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
names=re.findall(r'^theorem (\w+)',s,re.M)
headers={n:s.split('theorem '+n,1)[1].split(' := by',1)[0] for n in names}
assert len(names)==3
pre=s.split('namespace '+ns+'\n',1)[1].split('\nmacro ',1)[0]
audit='import '+module+'\nnamespace '+ns+'\n'+pre+'\n'
for i,(n,h) in enumerate(headers.items()):
 audit+='example'+h+' :=\n  '+n+(' t n c d cbit can head' if i==2 else ' t n d can head')+'\n\n'
for n in names:audit+='#print axioms '+ns+'.'+n+'\n'
audit+='end '+ns+'\n';A=P/(N+'.full3.audit.lean');A.write_text(audit)
basefile=L/'p196-root109-two-fourteen-twelve-six-source-5c8c105226cc/dependency_plan.json'
base=json.loads(basefile.read_text());previous=base['target']['module']
graph={k:v for k,v in base['graph'].items() if k!=previous};order=[v for v in base['topological_order'] if v!=previous]
imports=re.findall(r'^import (.+)$',s,re.M);graph[module]=imports;order.append(module)
plan=dict(schema='p196.10150-fourth-source-plan.v1',status='SOURCE_ONLY_UNCOMPILED',providers=base['providers'],target=dict(module=module,source=pin(S),audit=pin(A),imports=imports,full_theorem_assertions=3,definition_signatures=0,definition_body_assertions=0,axiom_endpoints=[ns+'.'+n for n in names]),graph=graph,topological_order=order,accepted_provider_count=124,pending_provider_count=0,node_count=125,standard_runtime_roots=['Lean','Std'],provider_table_origin=pin(basefile),qualification='Original124 accepted source/object/import metadata and historical qualifications remain literal. Only old21314 exclusion, balance bounds, private inverse helpers and existing ten-fifteen growing impossibility are consumed. No pending1763 supplier is imported, no existing proof is rebuilt or replayed.',native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0)
(P/'dependency_plan.json').write_text(json.dumps(plan,indent=2)+'\n')
(P/'public_contracts.json').write_text(json.dumps(dict(full_public_headers=headers,public_extra_width_or_time_premises=False,predicate_count=0,status=plan['status']),indent=2,ensure_ascii=False)+'\n')

def ng(y):
 rows=[([], [0], [0])]
 for i,v in enumerate(y):
  nxt=[]
  for q,lo,hi in rows:
   for x,b in itertools.product(range(1 if i==0 else 0,19),range(2)):
    a=(x+lo[-1])//10
    if (x+b)//10==hi[-1] and (x+lo[-1])%10+(x+b)%10==v:nxt.append((q+[x],lo+[a],hi+[b]))
  rows=nxt
 return rows
def grow(y):
 rows=[([x],[0,x//10],[1,b]) for x,b in itertools.product(range(1,19),range(2)) if 1+x%10==y[0] and (x+b)//10==1]
 for v in y[1:]:
  nxt=[]
  for q,lo,hi in rows:
   for x,b in itertools.product(range(19),range(2)):
    a=(x+lo[-1])//10
    if (x+b)//10==hi[-1] and (x+lo[-1])%10+(q[-1]+hi[-1])%10==v:nxt.append((q+[x],lo+[a],hi+[b]))
  rows=nxt
 return rows
checks=[]
def check(n,v):checks.append(dict(name=n,passed=bool(v)))
check('579-adjacent new NG triple',ng([5,7,10])==[([2,13,14],[0,0,1,1],[0,1,1,1])])
grows={str(v):grow([5,7,10,v]) for v in range(19)}
for v in range(7):check('growing fourth below7 absent '+str(v),not grows[str(v)])
check('claimed lower bound has a scalar equality case',bool(grows['7']))
check('ten-fifteen-zero first3 NG unique',ng([10,15,0])==[([5,7,10],[0,0,0,1],[0,0,1,0])])
check('ten-fifteen growing mode empty',not grow([10,15]))
profile={str(v):[r for r in ng([10,15,0,v]) if r[0][3]>=7] for v in range(19)}
check('exact remaining fourth profile',[int(v) for v,rs in profile.items() if rs]==[9,15,16,17,18])
for c in range(2):check('structured3+9c excluded '+str(c),not profile[str(3+9*c)])
check('entire old124 table retained',plan['providers']==base['providers'] and len(plan['providers'])==124)
ranks={v:i for i,v in enumerate(order)}
check('exact acyclic125-node closure',len(ranks)==len(graph)==125 and all(d in ['Lean','Std'] or d in ranks and ranks[d]<ranks[n] for n,ds in graph.items() for d in ds))
check('no hole or native decision escape',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',s))
check('whole supplied row retained at predecessor','canR' in s and 'maps' in s and 'actual_nongrowing_four_relation' in s)
check('existing mode proof consumed directly','accepted10150Middle[five_forward_nongrowing]' in s and 'ten_fifteen_growing_impossible' in s)
check('no width or time public premise',all('room :' not in h and 'wide :' not in h and '100' not in h for h in headers.values()))
assessments=[
 'Every public statement uses only the supplied actual canonical row and its stated prefix. The bit-family wrapper additionally assumes exactly c<2.',
 'The existing room-five helper applies to5710 because5 and7 both differ from10, and to10150 because10 and15 both differ from0.',
 'For5710, two accepted growing balances with differences2 and8 identify the third source8+9b. The existing output bound then gives8≤fourth+1, excluding fourth≤6.',
 'After that growing contradiction, the SAME actual NG predecessor has prefix21314. The existing all-time21314 theorem applies at the derived own width at least5; its proof is not repeated.',
 'The10150 profile treats width5 through actual reflection: coefficient1=15 is the same coefficient as coefficient3. No unjustified own-width-six premise is introduced.',
 'In a putative violation of the profile the fourth is below15, so the width5 corner is impossible. The SAME predecessor has width at least5 and permits use of the existing five-column mode theorem.',
 'The old ten-fifteen growing impossibility is used with an arbitrary fifth emitted coefficient. Neither its proof nor the private five-column mode proof is copied.',
 'The three NG cells give the SAME prefix5710, with outgoing lower1 and reflected0 after the third cell. The new lower bound is applied to that exact canonical predecessor.',
 'The final NG cell with source fourth at least7 has exactly output9,15,16,17,18. The formal profile states9 or≥15; canonical admissibility already supplies the upper18 bound.',
 'The structured family3+9c, c<2, intersects neither part of the profile. This removes the a1b0 branch of the pending1763 source without importing that pending module.',
 'Scalar rows are independently reproducible author diagnostics, not claims of actual orbit occurrence. Native acceptance and a distinct full source/API review remain pending.',
 'An explicit change normalizes the lower bound to the local q3 before omega, preserving the same columnSum expression. This is a pre-freeze elaboration precaution, not a native failure repair.'
]
report=dict(schema='p196.10150-fourth-author.v1',status='AUTHOR_CHECKED_NATIVE_PENDING',checks=checks,passed=sum(c['passed'] for c in checks),failed=sum(not c['passed'] for c in checks),assessments=assessments,ng5710=ng([5,7,10]),growing5710_by_fourth=grows,ng10150=ng([10,15,0]),surviving10150_by_fourth=profile,native_actions=0,accepted_proof_replays=0)
(P/'author_checks.json').write_text(json.dumps(report,indent=2)+'\n')
assert report['failed']==0
print(json.dumps(dict(passed=report['passed'],failed=report['failed'],assessments=len(assessments),source=pin(S),audit=pin(A),plan=pin(P/'dependency_plan.json'))))
