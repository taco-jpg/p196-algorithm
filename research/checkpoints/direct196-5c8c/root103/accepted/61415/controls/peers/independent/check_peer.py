from pathlib import Path
import hashlib,json,re

HERE=Path(__file__).resolve().parent
SRC=Path('/workspace/library-files/p196-root98-six-fourteen-fifteen-source-5c8c105226cc')
BASE=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-six-fourteen-fourteen-native-recovery-v1/stage/sources')
checks=[]
def check(name,ok,detail=None):
    checks.append({'name':name,'passed':bool(ok),'detail':detail})
def pin(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}
def identity(path,expected,name):
    data=path.read_bytes();actual=pin(data)
    check(name,all(actual[k]==expected[k] for k in actual),{'path':str(path),'actual':actual})
    return data.decode()
def clean(s):
    out=[];i=0;depth=0
    while i<len(s):
        if s.startswith('/-',i):depth+=1;i+=2;continue
        if depth and s.startswith('-/',i):depth-=1;i+=2;continue
        if depth:i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j;continue
        out.append(s[i]);i+=1
    return ''.join(out)
def imports(s):
    return [n for row in re.findall(r'^import\s+([^\n]+)',clean(s),re.M) for n in row.split()]
def norm(s):return re.sub(r'\s+','',s)

packet=json.loads((SRC/'path_map.json').read_text())
plan=json.loads((SRC/'dependency_plan.json').read_text())
source=identity(SRC/packet['source']['path'],packet['source'],'selected source exact')
audit=identity(SRC/packet['audit']['path'],packet['audit'],'selected audit exact')
for row in packet['files']:
    identity(SRC/row['path'],row,'packet '+row['path'])
check('packet all38',len(packet['files'])==38)
check('public2 and predicates2',len(re.findall(r'^theorem ',source,re.M))==2 and len(re.findall(r'^def ',source,re.M))==2)
check('source forbidden declarations absent',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',clean(source)))
check('audit forbidden declarations absent',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',clean(audit)))
check('exact imports',imports(source)==plan['target']['imports'])
check('old15815 entrance never applied','BFifteenEightFamilyReturn.previous_fifteen_eight_family' not in clean(source))
check('no new13911 dependency',all('ThirteenNineEleven' not in n for n in plan['providers']))

types={};definitions={}
for name in ['previous_fifteen_eight_seven_family','previous_six_fourteen_fifteen']:
    m=re.search(r'^theorem '+name+r'\n(.*?)\s*:= by',source,re.S|re.M)
    types[name]=m.group(1)
    candidates=re.findall(r'^example\n(.*?)\s*:=\n\s*'+name+r'\b',audit,re.S|re.M)
    check('full public type '+name,any(norm(t.split('\nexample\n')[-1])==norm(types[name]) for t in candidates))
    check('axiom endpoint '+name,audit.count('#print axioms Direct196Overflow.BSixFourteenFifteenReturn.'+name)==1)
for name in ['FifteenEightSevenFamilyEarlierAt','SixFourteenFifteenEarlierAt']:
    tail=source.split('\ndef '+name,1)[1]
    body=tail.split(': Prop :=\n',1)[1].split('\n\n\n',1)[0].rstrip()
    definitions[name]=body
    check('literal full predicate '+name,norm('('+body+') := rfl') in norm(audit))
    check('predicate signature '+name,'#check ('+name+' :' in audit)
    check('predicate axiom endpoint '+name,audit.count('#print axioms Direct196Overflow.BSixFourteenFifteenReturn.'+name)==1)
check('arbitrary fourth main entrance','columnSum d n 3' not in types['previous_six_fourteen_fifteen'])
check('own width4 main entrance','(room : 4≤n)' in types['previous_six_fourteen_fifteen'])
check('own width5 family entrance','(room : 5≤n)' in types['previous_fifteen_eight_seven_family'])
check('actual orbit both entrances',all('Canonical (orbit 196 t) d n' in t for t in types.values()))
check('whole377 same selected row','BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt (t-1) R r' in definitions['SixFourteenFifteenEarlierAt'])
check('whole7147 same selected row','BFifteenEightFamilyReturn.SevenFourteenSevenEarlierAt (t-1) R r' in definitions['FifteenEightSevenFamilyEarlierAt'])
check('new15816 same selected row','FifteenEightSevenFamilyEarlierAt (t-1) R 0 1 r' in definitions['SixFourteenFifteenEarlierAt'])
check('free final growing bit retained','∃ f l c : Nat,f<2 ∧ l<2 ∧ c<2' in definitions['SixFourteenFifteenEarlierAt'])
check('far3 one family preserved','carry (columnSum r R) (R-3)=1' in definitions['FifteenEightSevenFamilyEarlierAt'])

provider_sources={};order=plan['topological_order'];positions={m:i for i,m in enumerate(order)}
for module,row in plan['providers'].items():
    path=Path(row['source']['path'])
    if not path.exists():path=BASE/Path(*module.split('.')).with_suffix('.lean')
    text=identity(path,row['source'],'provider source '+module)
    provider_sources[module]=text
    actual_imports=imports(text)
    check('actual imports '+module,actual_imports==row['imports']==plan['graph'][module],actual_imports)
    check('topology '+module,all(dep in {'Lean','Std'} or dep in positions and positions[dep]<positions[module] for dep in actual_imports))
check('99providers100nodes',len(plan['providers'])==99 and len(plan['graph'])==100 and len(order)==100 and len(set(order))==100)
check('target topology',all(dep in {'Lean','Std'} or positions[dep]<positions[plan['target']['module']] for dep in imports(source)))
reachable=set()
def visit(m):
    if m in {'Lean','Std'} or m in reachable:return
    reachable.add(m)
    for n in plan['graph'][m]:visit(n)
visit(plan['target']['module'])
check('minimal exact closure',reachable==set(plan['graph'])==set(order))
check('standard roots exact',set(n for edges in plan['graph'].values() for n in edges if not n.startswith('P196.'))==set(plan['standard_imports'])=={'Lean','Std'})

parents={}
for label in ['61414','1518']:
    p=SRC/'reference'/label
    original=json.loads((p/'providers.json').read_text())['providers'];parents[label]=original
    check('parent97 '+label,len(original)==97 and all(plan['providers'][m]==r for m,r in original.items()))
    outcome=json.loads((p/'outcome.json').read_text())
    registry=json.loads((p/'accepted.json').read_text())
    completion=json.loads((p/'completion.json').read_text())
    module='P196.Direct196Overflow.'+('BSixFourteenFourteenReturn' if label=='61414' else 'BFifteenEightFamilyReturn')
    row=plan['providers'][module]
    check('parent selected source '+label,pin((p/'source.lean').read_bytes())=={k:row['source'][k] for k in ['bytes','sha256','git_blob']})
    check('parent selected audit '+label,pin((p/'audit.lean').read_bytes())=={k:row['audit'][k] for k in ['bytes','sha256','git_blob']})
    check('parent4 original actions '+label,len(row['evidence']['original_actions'])==4 and all(a['exit_code']==0 and a['status']=='passed' for a in row['evidence']['original_actions']))
    check('parent original outcome body '+label,pin((p/'outcome.json').read_bytes())=={k:row['evidence']['outcome'][k] for k in ['bytes','sha256','git_blob']})
    check('parent registry body '+label,pin((p/'accepted.json').read_bytes())=={k:row['evidence']['registry'][k] for k in ['bytes','sha256','git_blob']})
    check('parent completion body '+label,pin((p/'completion.json').read_bytes())=={k:row['evidence']['completion'][k] for k in ['bytes','sha256','git_blob']})
check('both97 parent rows identical',parents['61414']==parents['1518'])
api=json.loads((SRC/'api_provenance.json').read_text())
check('exact7 private aliases',len(api['private_aliases'])==7 and source.count('mkPrivateNameCore')==7)
for a in api['private_aliases']+api['public_apis']:
    module=a['module'];name=a.get('private_name',a.get('name'))
    check('actual API header '+name,a['exact_header'] in provider_sources[module])
    if 'alias' in a:
        pattern='`'+a['module']+'\n    `'+a['namespace']+'.'+a['private_name']
        check('official private alias '+a['alias'],pattern in source)

assessment=json.loads((HERE/'assessments.json').read_text())
report={'schema':'p196.root100.61415.independent-source-peer.v1','status':'SOURCE_PEER_COMPLETE_NATIVE_PENDING' if all(c['passed'] for c in checks) else 'PEER_CHECK_FAILURE','author':'issue_frontier','reviewer':'root','independence_qualification':'Root suggested377/7147 reuse and corrected the raw growing-family interpretation before Frontier authored this source. Root did not author its formal proof. This independent source/type/API review does not claim independence from the earlier mathematical discussion.','source':packet['source'],'audit':packet['audit'],'plan':pin((SRC/'dependency_plan.json').read_bytes()),'checks':checks,'passed':sum(c['passed'] for c in checks),'failed':sum(not c['passed'] for c in checks),'assessments':assessment,'provider_import_edges':sum(len([n for n in row['imports'] if n.startswith('P196.')]) for row in plan['providers'].values()),'native_actions':0,'provider_object_reads':0,'provider_rebuilds':0,'provider_replays':0,'transition_queries':0,'qualification':'Source/API review only. Exact Lean elaboration and kernel acceptance remain pending. No source repair or stronger width8 claim is made.'}
(HERE/'report.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
(HERE/'public_types.json').write_text(json.dumps(types,indent=2,ensure_ascii=False)+'\n')
(HERE/'expanded_predicates.json').write_text(json.dumps(definitions,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:report[k] for k in ['status','passed','failed','provider_import_edges']}))
print(json.dumps([c for c in checks if not c['passed']],ensure_ascii=False))
