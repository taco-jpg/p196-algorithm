from pathlib import Path
import hashlib,json,re,os
os.sched_setaffinity(0,{6})
P=Path('/workspace/library-files/p196-root110-ten-six-zero-fourth-source-5c8c105226cc')
O=Path(__file__).resolve().parent
checks=[]
def check(name,ok,detail=None):
    checks.append(dict(name=name,passed=bool(ok),detail=detail))
    if not ok:raise AssertionError(name)
def pin(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
mp=json.loads((P/'path_map.json').read_bytes());bodies={}
for name,p in mp['files'].items():
    b=(P/name).read_bytes();check('whole packet body '+name,pin(b)==normal(p));bodies[name]=b
s=bodies['BTenSixZeroFourthReturn.lean'].decode();a=bodies['BTenSixZeroFourthReturn.full3.audit.lean'].decode()
plan=json.loads(bodies['dependency_plan.json']);t=plan['target'];providers=plan['providers']
check('selected source pin',pin(s.encode())==normal(t['source']))
check('selected full audit pin',pin(a.encode())==normal(t['audit']))
check('actual module scope',t['module']=='P196.Direct196Overflow.BTenSixZeroFourthReturn')
names=['previous_ten_six_zero_three_or_twelve','actual_ten_six_zero_twelve_impossible','previous_ten_six_zero_three']
ns='Direct196Overflow.BTenSixZeroFourthReturn.'
check('exact public theorem inventory',re.findall(r'^theorem (\w+)',s,re.M)==names)
check('exact public predicate inventory',re.findall(r'^def (\w+)',s,re.M)==['TenSixZeroThreeEarlierAt'])
check('source proof constructs',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s))
check('no unavailable by_contra tactic','by_contra' not in s)
check('exact source axiom endpoints',re.findall(r'^#print axioms (\S+)',s,re.M)==[ns+n for n in names+['TenSixZeroThreeEarlierAt']])
check('exact audit axiom endpoints',re.findall(r'^#print axioms (\S+)',a,re.M)==[ns+n for n in names+['TenSixZeroThreeEarlierAt']])
headers=[]
for name in names:
    h=s.split('theorem '+name+'\n',1)[1].split(':=',1)[0].strip();headers.append(h)
    check('complete public header in audit '+name,('example\n    '+h) in a)
    check('unrestricted public entrance '+name,not any(q in h.split(':\n',1)[0] for q in ['(room','(wide','(clock','(mode']))
rhs=s.split('def TenSixZeroThreeEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1].split('\n\ntheorem ',1)[0].strip()
arhs=a.split('TenSixZeroThreeEarlierAt t n d = (\n',1)[1].split(') := rfl',1)[0].strip()
check('entire same-row predicate audit literal',rhs==arhs)
check('three complete finite joins',rhs.count('(∀ i,')==3 and rhs.count('nextWidth (columnSum ')==3)
check('three selected canonical predecessor rows',all(f'Canonical (orbit 196 (t-{k}))' in rhs for k in (1,2,3)))
check('twelve physical cuts',rhs.count('actualState ')==12)
check('all three NoOverflow relations',rhs.count('NoOverflow ')==3)
check('derived width and clock',rhs.startswith('Canonical ') and '9≤n ∧ 6≤t ∧' in rhs)
old=json.loads(bodies['references/old124.plan.json'])
check('exact140 accepted providers',len(providers)==140 and len(old['providers'])==124)
for n,p in old['providers'].items():check('literal inherited row '+n,providers[n]==p)
imports=lambda b:re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
graph={n:p['imports'] for n,p in providers.items()};graph[t['module']]=t['imports']
check('complete141 graph',len(graph)==141 and graph==plan['graph'])
check('target source imports',imports(s.encode())==t['imports'])
check('audit imports only candidate',imports(a.encode())==[t['module']])
seen={'Lean','Std'}
for n in plan['topological_order']:
    check('topological source node '+n,n not in seen and all(d in seen for d in graph[n]));seen.add(n)
needed=set();roots=set()
def visit(n):
    if n in ('Lean','Std'):roots.add(n);return
    if n in needed:return
    needed.add(n)
    for d in graph[n]:visit(d)
visit(t['module']);check('minimal complete closure',needed==set(graph) and roots=={'Lean','Std'})
for n in set(providers)-set(old['providers']):
    b=bodies['references/closure/'+n+'.lean'];check('new closure source and imports '+n,pin(b)==normal(providers[n]['source']) and imports(b)==providers[n]['imports'])
apis=json.loads(bodies['used_api_declarations.json'])
for key,d in apis.items():
    candidates=[b.decode() for b in bodies.values() if pin(b)==normal(d['source'])]
    check('whole original API declaration '+key,bool(candidates) and any(d['complete_declaration'] in x for x in candidates))
ten=set(re.findall(r'accepted1060Ten\[([A-Za-z0-9_]+)\]',s))
check('exact seven private Ten aliases',ten=={'actual_width_at_least_three','ng_cell','ng_old_inverse','ng_one_one_zero','ng_zero_one_nine','ng_zero_zero_zero','nongrowing_next_cut'})
check('exact one private Terminal alias',set(re.findall(r'accepted1060Terminal\[([A-Za-z0-9_]+)\]',s))=={'actual_one_five_dead_four'})
for short in ['Terminal','Survivor']:
    r=json.loads(bodies['references/CP162'+short+'.result.json']);n=r['target']['module'];p=providers[n]
    check('original '+short+' literal acceptance',p['evidence']['original_result']==r and r['status']=='PASSED' and normal(p['source'])==normal(r['target']['source']) and normal(p['object'])==normal(r['object']))
    check('original '+short+' three-gate boundary',len(r['stages'])==3 and all(x['status']=='passed' and x['exit_code']==0 and not x['wall_timeout'] and x['limits']['cpu_seconds']==1200 and x['limits']['wall_seconds']==1210 for x in r['stages']))
    check('original '+short+' proper axiom boundary',r['same_object_unchanged'] and r['build_axioms']==r['imported_axioms'] and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in r['build_axioms'].values()))
def inverse(y,g):
    rows=[([], [0], [0])]
    if g:rows=[([x],[0,x//10],[1,f]) for x in range(1,19) for f in range(2) if 1+x%10==y[0] and (x+f)//10==1]
    for i in range(1 if g else 0,len(y)):
        nxt=[]
        for q,lo,hi in rows:
            for x in range(1 if i==0 else 0,19):
                for f in range(2):
                    if (x+f)//10!=hi[-1]:continue
                    emission=(x+lo[-1])%10+((q[-1]+hi[-1])%10 if g else (x+f)%10)
                    if emission==y[i]:nxt.append((q+[x],lo+[(x+lo[-1])//10],hi+[f]))
        rows=nxt
    return rows
scalar=[]
for c in (0,1):
    for y,want in [([10,6,0,3+9*c],[5,3,0,1+5*c]),([5,3,0,1+5*c],[2,11,9,10+2*c])]:
        ng=inverse(y,False);g=inverse(y,True);check('independent exact first-two mode '+str(y),len(ng)==1 and ng[0][0]==want and g==[]);scalar.append(dict(head=y,ng=ng,g=g))
    y=[2,11,9,10+2*c];ng=inverse(y,False);g=inverse(y,True)
    check('independent neutral-nine split '+str(y),{tuple(x[0]) for x in ng}=={(1,5,9,15+c),(1,5,14,14+c)} and bool(g)==(c==0) and all(x[0][:2]==[11,18] for x in g));scalar.append(dict(head=y,ng=ng,g=g,g_requires_existing_actual211_mode=True))
for y in [[1,5,9,16],[1,5,14,14],[1,5,14,15]]:
    ng=inverse(y,False);g=inverse(y,True);check('independent dead four-cell trace '+str(y),ng==g==[]);scalar.append(dict(head=y,ng=ng,g=g))
y=[1,5,9,15];ng=inverse(y,False);g=inverse(y,True)
check('retained15915 not excluded',ng==[] and {tuple(x[0]) for x in g}=={(10,4,5,9),(10,13,5,9)});scalar.append(dict(head=y,ng=ng,g=g))
check('exact bit parameter arithmetic',all(((3+9*c)//2,(3+9*c)%2,(1+5*c-1)//2,(1+5*c-1)%2,(10+2*c)//2,(10+2*c)%2,(10+2*c-1)//2,(10+2*c-1)%2)==(1+5*c,1-c,2*c,c,5+c,0,4+c,1) for c in (0,1)))
assessments=[
 'All three public entrances retain only actual canonicality and the displayed head; the family theorem also retains the original bit parameter.',
 'The ten-six-zero growth contradiction handles the leading-nine/low-zero overflow case, rather than applying the one-through-eight growing frame outside its domain.',
 'The five-three-zero growth contradiction uses the accepted lower output bound5≤3+1.',
 'The first nongrowing row retains530(1+5c), low0000, far000(1-c).',
 'The second nongrowing row retains2119(10+2c), low0111, far111c.',
 'The third mode is the existing actual211 arbitrary-fourth theorem; raw scalar growing1118 traces are not falsely deleted without that accepted actual-orbit result.',
 'The neutral-nine cell retains both159(15+c) and1514(14+c) alternatives before actual restrictions.',
 'The existing actual1514-large theorem removes only its matching second alternative at the derived width.',
 'The15916 obstruction reuses the accepted first-one wrapper, two balances and the A5 output upper15.',
 'The fourth-three15915 row remains explicit and is not claimed impossible.',
 'Reflection derives width≥7; no width premise is inserted into the public statement.',
 'After c0, the width7 odd middle and width8 conflicting physical carries derive width≥9.',
 'All three canonical rows are normalized to t-1,t-2,t-3, using Nat subtraction identities.',
 'The original actual-width clock supplier on the same final row derives3≤t-3 and hence6≤t.',
 'The complete predicate keeps all three finite column maps and equal-width identities.',
 'All24 low/far carries and all12 physical cuts retain their original selected rows.',
 'All three original NoOverflow relations remain in the predicate and expanded audit.',
 'Seven Ten private names and one CP162 private wrapper retain their exact defining modules.',
 'The two CP162 original receipts retain three gates and1210-second wall qualification; no fourth gate is imputed.',
 'Root supplied the initial mathematical outline; this is a distinct complete source/API review, not a claim of independent discovery. Native verification is still required.'
]
report=dict(schema='p196.1060.root-distinct-peer.v1',status='SOURCE_API_PASS_NATIVE_PENDING',reviewer='/root',source_author='/root/issue_frontier',outline_contribution_disclosed=True,source=pin(s.encode()),audit=pin(a.encode()),plan=pin(bodies['dependency_plan.json']),source_packet_map='e61f69127f7c92aca61d1e36a49aee8a44af0554',checks=checks,passed=len(checks),failed=0,assessments=assessments,scalar_rows=scalar,full_theorem_assertions=3,definition_signatures=1,definition_body_assertions=1,provider_count=140,node_count=141,native_actions=0,accepted_provider_rebuilds=0,accepted_provider_replays=0,raw_object_reads=0)
(O/'peer_report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ('status','passed','failed','provider_count','node_count')}))
