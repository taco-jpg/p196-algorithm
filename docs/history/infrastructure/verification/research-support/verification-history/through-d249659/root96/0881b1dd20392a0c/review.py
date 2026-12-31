from pathlib import Path
import json,hashlib,re
W=Path(__file__).resolve().parent;I=W/'input';B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
checks=[]
def ck(s,b):checks.append({'check':s,'passed':bool(b)})
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def compact(s):return re.sub(r'\s+','',s)
def imports(s):return re.findall(r'^import ([A-Za-z0-9_.]+)$',s,re.M)
def body(s,n):return s[s.index('def '+n):].split(':=',1)[1].split('\n\n',1)[0].strip()
M=json.loads((I/'packet_map.json').read_text());P=json.loads((I/'dependency_plan.json').read_text())
S=(I/M['source']['relative_path']).read_text();A=(I/M['audit']['relative_path']).read_text()
for r in M['payloads']:ck('complete packet '+r['path'],dig((I/r['path']).read_bytes())==norm(r))
ck('33 complete payloads',len(M['payloads'])==33)
ck('source and audit selection',dig(S.encode())==P['source'] and dig(A.encode())==P['audit'])
th=['strengthen_same_fifteen_eight_family','previous_fifteen_eight_sixteen_sixteen'];pr=['SevenFourteenSevenSixteenAt','FifteenEightSixteenSixteenAt']
ck('complete theorem inventory',re.findall(r'^theorem (\w+)',S,re.M)==th)
ck('complete predicate inventory',re.findall(r'^def (\w+)',S,re.M)==pr)
ck('only one composition helper',re.findall(r'^private theorem (\w+)',S,re.M)==['strengthen_seven_fourteen_seven'])
ck('no prohibited proof construct',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',S))
eps=['Direct196Overflow.BFifteenEightSixteenSixteenReturn.'+n for n in th+pr]
ck('source four endpoints',re.findall(r'^#print axioms (.+)$',S,re.M)==eps)
ck('audit four endpoints',re.findall(r'^#print axioms (.+)$',A,re.M)==eps)
ck('full2 and two predicate signatures',len(re.findall(r'^#check ',A,re.M))==4)
ck('two full body equalities',len(re.findall(r'^example ',A,re.M))==2 and A.count(':= rfl')==2)
ck('no misplaced declaration documentation','/--' not in A)
ck('single audit import',imports(A)==[P['module']])
J=json.loads((I/'public_types.json').read_text())
for r in J['theorems']:
 m=re.search(r'^theorem '+r['name']+r'\b(.*?) := by',S,re.M|re.S)
 ck('complete public type '+r['name'],m and compact('theorem '+r['name']+m[1])==compact(r['statement']))
for r in J['predicates']:ck('complete public predicate '+r['name'],compact(body(S,r['name']))==compact(r['complete_body']))
parent=(I/'reference/parent_source.lean.txt').read_text();sixteen=(I/'reference/sixteen_source.lean.txt').read_text()
for oldn,newn,end in [('SevenFourteenSevenEarlierAt',pr[0],') ∧\n    u=1'),('FifteenEightFamilyEarlierAt',pr[1],') ∧\n    SevenFourteenSevenSixteenAt')]:
 old=body(parent,oldn);new=body(S,newn)
 ck('complete original tuple '+oldn,compact('Canonical'+old.split('    Canonical',1)[1])==compact('Canonical'+new.split('    (Canonical',1)[1].split(end,1)[0]))
 ck('literal whole parent conjunct '+oldn,new.startswith(oldn+' t n '+('a j d' if oldn.startswith('Fifteen') else 'd')+' ∧'))
for label,text in [
 ('same oldest source gets public1670','(t-1) R u v r roomR ubit order canR source'),
 ('same oldest source gets public1616','(t-1) R v r vbit roomR canR refined'),
 ('same oldest full1616 retained','u=1 ∧ SixteenSixteenEarlierAt (t-1) R v r ∧ (v=1 → 7≤n)'),
 ('own-width conditional only','have wide : 6≤R := incoming.2.2.2.2.2.1 vOne'),
 ('inner time derived','have olderClock : 4≤t-1 := incoming.2.2.2.2.1'),
 ('same parent row strengthened','have extended := strengthen_seven_fourteen_seven (t-1) R r older'),
 ('outer time derived','have olderClock : 5≤t-1 := extended.2.1'),
 ('existing1518 direct supplier','BFifteenEightFamilyReturn.previous_fifteen_eight_family')]:ck(label,text in S)

# Independent expansion from actual declarations; the author registry is unused.
defs={}
for n,text,params,bound in [
 (pr[0],S,'t n d','r R u v w l c'),(pr[1],S,'t n a j d','r R l c'),
 ('SevenFourteenSevenEarlierAt',parent,'t n d','r R u v w l c'),('FifteenEightFamilyEarlierAt',parent,'t n a j d','r R l c'),
 ('SixteenSixteenEarlierAt',sixteen,'t n v d','r R l c'),('EightEightEarlierAt',sixteen,'t n v d','r R l c a b f')]:defs[n]=(body(text,n),params.split(),bound.split())
pattern=re.compile(r'\b('+'|'.join(defs)+r')\b')
def expand(root):
 serial=0
 def go(n,args):
  nonlocal serial
  serial+=1;s,pars,vars=defs[n];sub=dict(zip(pars,args));sub.update({v:v+'__'+str(serial) for v in vars})
  s=re.sub(r"\b[A-Za-z_][A-Za-z0-9_']*\b",lambda m:sub.get(m[0],m[0]),s)
  while (m:=pattern.search(s)):
   end=m.end();argv=[]
   for _ in defs[m[0]][1]:
    while s[end].isspace():end+=1
    start=end
    if s[end]=='(':
     depth=1;end+=1
     while depth:depth+=(s[end]=='(')-(s[end]==')');end+=1
    else:
     q=re.match(r"[A-Za-z_][A-Za-z0-9_']*",s[end:]);assert q;end+=len(q[0])
    argv.append(s[start:end])
   s=s[:m.start()]+'('+go(m[0],argv)+')'+s[end:]
  return s
 return go(root,defs[root][1])
def unwrap(s):
 s=compact(s)
 while s.startswith('(') and s.endswith(')'):
  d=0;whole=True
  for i,c in enumerate(s):
   d+=(c=='(')-(c==')')
   if d==0 and i<len(s)-1:whole=False;break
  if not whole:break
  s=s[1:-1]
 return s
bodies=re.findall(r'^example .*?=\n(.*?) := rfl',A,re.M|re.S)
ck('two complete extracted audit expressions',len(bodies)==2)
for n,b in zip(pr,bodies):ck('independent transitive body expansion '+n,unwrap(expand(n))==unwrap(b))
Q=P['providers'];order=P['topological_order'];ck('exact129/130',len(Q)==P['provider_count']==129 and P['p196_graph_nodes']==130)
ck('exact target imports',imports(S)==P['imports']);ck('Lean Std only',P['standard_runtime_roots']==['Lean','Std'])
for tag in ['parent','seven','sixteen']:
 old=json.loads((I/('reference/'+tag+'_plan.json')).read_text())
 ck('all original '+tag+' provider records literal',all(Q.get(n)==r for n,r in old['providers'].items()))
roots=[B/'root95-sixteen-sixteen-unused-native-retry-v2/stage/sources',B/'root95-fifteen-eight-family-native-recovery-v1/stage/sources',B/'root95-sixteen-seven-unused-native-retry-v2/stage/sources']
ready=set();graph={};loc=[]
for n in order:
 r=Q[n];candidates=[p/(n.replace('.','/')+'.lean') for p in roots]
 f=next((p for p in candidates if p.is_file() and dig(p.read_bytes())==norm(r['source'])),None)
 ck('actual source '+n,f is not None)
 ds=imports(f.read_text()) if f else r['imports'];ck('actual imports '+n,ds==r['imports'])
 ck('topological dependency '+n,n not in ready and all(d in ready or d in ['Lean','Std'] for d in ds))
 ready.add(n);graph[n]=ds
 if f:loc.append(dict(module=n,path=str(f),**dig(f.read_bytes())))
ck('complete unique provider order',len(order)==len(set(order))==129 and set(order)==set(Q))
graph[P['module']]=P['imports'];seen=set()
def visit(n):
 if n in ['Lean','Std'] or n in seen:return
 assert n in graph;seen.add(n)
 for d in graph[n]:visit(d)
visit(P['module']);ck('all and only reachable130 nodes',seen==set(graph) and len(seen)==130);ck('literal source graph',graph==P['graph'])
for tag,n in [('parent','BFifteenEightFamilyReturn'),('seven','BSixteenSevenZero'),('sixteen','BSixteenSixteenReturn')]:
 o=json.loads((I/('reference/'+tag+'_outcome.json')).read_text());r=Q['P196.Direct196Overflow.'+n]
 ck('actual four-gate supplier '+tag,o['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4 and len(o['actions'])==4 and all(a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout'] for a in o['actions']))
 for k in ['source','audit','object']:ck('accepted '+tag+' '+k,norm(r[k])==norm(o[k]))
 ck('literal supplier actions '+tag,r['actions']==o['actions'])
 ck('complete supplier axiom map '+tag,r['axioms']==o['axioms'] and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in o['axioms'].values()))
ck('historical qualifications retained',not P['historical_fourth_gate_imputed'] and not P['canonical_adoption_imputed'])
assessments=[
 'The actual public endpoint has exactly the original two bit bounds, width-five, canonical196 orbit and specified-head premises; no new entry assumption.',
 'The old full parent predicates are first conjuncts; the complete35/28-field witness tuples are literal and receive no new proof credit.',
 'The private proof destructs the existing witness once and applies public1670 and public1616 to its exact r/R/u/v; no predecessor reselection.',
 'The1670 result forces u=1 from existing source width and v≤u, then the head rewrite retains the same actual digits, time and width.',
 'Complete1616 history includes its complete884 predecessor classification, four carry cuts, maps, emissions and both short-width corners.',
 'The returned clock4≤t−1 implies t≥5; applying on the outer same row then yields5≤t−1 and current t≥6 without a positive-clock premise.',
 'The width-seven conclusion is conditional on retained older v=1 and uses its own width plus the original growth equation; the outer nongrowing equality transports it.',
 'The width-six/v=0 arm remains. Neither theorem concludes whole1518 impossibility, whole1616 impossibility or unconditional width-seven.',
 'All old R5/R6 reflection corners and both carry orders are retained exactly.',
 'The independently expanded audit expressions use the actual six declarations and fresh bound names; all inherited predicate bodies are present.',
 'The source reuses the three accepted public suppliers, with no generic helper proof copies or new axioms.',
 'This is complete source/API review, not a native acceptance. Strict compile, kernel replay, imported axiom audit and full-type audit remain required.'
]
report=dict(schema='p196.fifteen-eight-sixteen-sixteen.independent-peer.v1',status='SOURCE_API_PASS_NATIVE_PENDING' if all(c['passed'] for c in checks) else 'SOURCE_API_FINDINGS_NATIVE_PENDING',reviewer='/root',source_author='/root/lean_environment/retained169_scope_check',role_disclosure='Root proposed the composition objective; the child authored source and expanded audit. Root independently reviewed all statements, witness reuse, accepted suppliers and the transitive audit expansion.',source=dig(S.encode()),audit=dig(A.encode()),dependency_plan=dig((I/'dependency_plan.json').read_bytes()),packet=dig((I/'packet_map.json').read_bytes()),passed=sum(c['passed'] for c in checks),failed=sum(not c['passed'] for c in checks),checks=checks,mathematical_scope_assessments=assessments,full_theorem_assertions=2,definition_signatures=2,definition_body_assertions=2,axiom_endpoint_count=4,provider_count=129,p196_graph_nodes=130,native_actions=0,accepted_dependency_rebuilds=0,accepted_dependency_replays=0,p196_status='UNDECIDED')
(W/'review.json').write_text(json.dumps(report,indent=2)+'\n');(W/'source_materialization.json').write_text(json.dumps(loc,indent=2)+'\n')
print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':report['failed'],'assessments':len(assessments),'findings':[x for x in checks if not x['passed']]},indent=2))
