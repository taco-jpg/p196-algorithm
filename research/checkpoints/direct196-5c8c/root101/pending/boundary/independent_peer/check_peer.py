from pathlib import Path
import hashlib,json,re

HERE=Path(__file__).resolve().parent
SRC=Path('/workspace/library-files/p196-root98-six-fourteen-fifteen-boundary-source-5c8c105226cc')
STAGED=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root100-thirteen-nine-eleven-native-v1/stage/sources')
checks=[]
def check(name,ok,detail=None):
    checks.append(dict(name=name,passed=bool(ok),detail=detail))
def pin(data):
    return dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())
def identity(path,expected,name):
    data=path.read_bytes(); actual=pin(data)
    check(name,all(actual[k]==expected[k] for k in actual),dict(path=str(path),actual=actual))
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
def imports(s):return [n for row in re.findall(r'^import\s+([^\n]+)',clean(s),re.M) for n in row.split()]
def norm(s):return re.sub(r'\s+','',s)
def definition(s,n):return s[s.index('def '+n):].split('\n\n',1)[0].strip()
def header(s,n):return s[s.index('theorem '+n)+len('theorem '+n):].split(' := by',1)[0].strip()
def read(rel):return (SRC/rel).read_text()

packet=json.loads(read('path_map.json'))
plan=json.loads(read('dependency_plan.json'))
metadata=json.loads(read('public_types.json'))
check('original source packet map identity',pin((SRC/'path_map.json').read_bytes())['git_blob']=='c677bcfe89732e0bc7feb7a46fbb3b36d27a8f1e')
check('original plan identity',pin((SRC/'dependency_plan.json').read_bytes())['git_blob']=='eb9136ce44b16dc721d2c7f4752e9f0cf553ab5d')
for r in packet['files']:identity(SRC/r['path'],r,'complete packet '+r['path'])
check('complete54 payloads',len(packet['files'])==54 and sum(r['bytes'] for r in packet['files'])==2602605)

sources={};types={};predicates={}
for target in plan['targets']:
    module=target['module'];ns=module.removeprefix('P196.')
    source=identity(SRC/target['source']['path'],target['source'],'target source '+module)
    audit=identity(SRC/target['audit']['path'],target['audit'],'target full audit '+module)
    sources[module]=source
    check('actual source imports '+module,imports(source)==target['imports']==plan['graph'][module])
    check('audit imports only target '+module,imports(audit)==[module])
    check('forbidden source declarations absent '+module,not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',clean(source)))
    check('forbidden audit declarations absent '+module,not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',clean(audit)))
    pub=re.findall(r'^theorem (\w+)',source,re.M);defs=re.findall(r'^def (\w+)',source,re.M)
    check('public theorem count '+module,len(pub)==target['public_theorems'])
    check('predicate count '+module,len(defs)==target['predicates'])
    meta=next(m for m in metadata['modules'] if m['module']==module)
    check('metadata complete theorem inventory '+module,[r['name'] for r in meta['theorems']]==[ns+'.'+n for n in pub])
    check('metadata complete predicate inventory '+module,[r['name'] for r in meta['predicates']]==[ns+'.'+n for n in defs])
    expected=[ns+'.'+n for n in pub+defs]
    check('all source axiom endpoints '+module,re.findall(r'^#print axioms (\S+)',source,re.M)==expected)
    check('all audit axiom endpoints '+module,re.findall(r'^#print axioms (\S+)',audit,re.M)==expected)
    check('all full audit examples '+module,len(re.findall(r'^example\b',audit,re.M))==len(expected))
    check('all predicate signatures '+module,len(re.findall(r'^#check\b',audit,re.M))==len(defs))
    for d in meta['theorems']:
        n=d['name'].rsplit('.',1)[1];actual=header(source,n);types[d['name']]=actual
        check('literal full header '+d['name'],actual==d['header'])
        check('metadata type reconstructs actual '+d['name'],norm(actual)==norm(d['arguments']+':'+d['result']))
        args=re.sub(r'\((history|room|low|far|can|head)\s*:',r'(_\1 :',d['arguments'])
        full='example : ∀ '+args+',\n    '+d['result']+' :=\n  '+d['name']
        check('complete imported type assertion '+d['name'],full in audit)
    for d in meta['predicates']:
        n=d['name'].rsplit('.',1)[1];decl=definition(source,n);body=decl.split(':=',1)[1].strip();predicates[d['name']]=body
        check('literal predicate metadata '+d['name'],decl==d['definition'].strip())
        check('complete expanded body assertion '+d['name'],norm('= ('+body+') := rfl') in norm(audit))
        check('full predicate signature '+d['name'],('#check ('+d['name']+' : '+d['signature']+')') in audit)
    check('no predecessor reselection helper '+module,'previous_columns' not in clean(source))
    check('no private name extraction '+module,'mkPrivateNameCore' not in clean(source))

core=sources['P196.Direct196Overflow.BSixFourteenFifteenBoundary'];thin=sources['P196.Direct196Overflow.BThirteenNineElevenBoundary']
old0=read('reference/61415/source.lean');old1=read('reference/13911/source.lean')
for new,old,newname,oldname,stop in [
    (core,old0,'SixFourteenFifteenBoundaryAt','SixFourteenFifteenEarlierAt','\n    ) ∧ 8≤R'),
    (thin,old1,'ThirteenNineElevenBoundaryAt','ThirteenNineElevenEarlierAt','\n    ) ∧ BSixFourteenFifteenBoundary')]:
    nd=definition(new,newname);od=definition(old,oldname)
    oldbody=od[od.index('    Canonical',od.index('∃')):]
    newbody=nd.split('    (\n',1)[1].rsplit(stop,1)[0]
    check('entire selected original body literal '+newname,newbody==oldbody)
check('family entire original history retained',predicates['Direct196Overflow.BSixFourteenFifteenBoundary.FifteenEightSevenBoundaryAt'].startswith('BSixFourteenFifteenReturn.FifteenEightSevenFamilyEarlierAt t n a j d ∧'))
check('main original width4 entrance','(room : 4≤n)' in types['Direct196Overflow.BSixFourteenFifteenBoundary.previous_six_fourteen_fifteen_boundary'])
check('outer original width4 entrance','(room : 4≤n)' in types['Direct196Overflow.BThirteenNineElevenBoundary.previous_thirteen_nine_eleven_boundary'])
check('no new fourth entry restriction',all('columnSum d n 3' not in types[n] for n in types if '.previous_' in n))
check('new selected61415 body returned literally','body,bounds.1,bounds.2.2.2' in core)
check('new selected13911 body returned literally','r,R,l,c,body,boundary' in thin)
check('main original entry selected once',core.count('BSixFourteenFifteenReturn.previous_six_fourteen_fifteen ')==1)
check('outer original entry selected once',thin.count('BThirteenNineElevenReturn.previous_thirteen_nine_eleven ')==1)
check('older61415 entry applied on exact r/R','(t-1) R r (by omega) canR source' in thin)
check('new61415 entry selected once',thin.count('BSixFourteenFifteenBoundary.previous_six_fourteen_fifteen_boundary')==1)
check('width377 no new ancestry selection','previous_' not in clean(core.split('theorem three_seven_seven_zero_one_width',1)[1].split('theorem seven_fourteen_seven_zero_one_width',1)[0]))
check('width7147 no new ancestry selection','previous_' not in clean(core.split('theorem seven_fourteen_seven_zero_one_width',1)[1].split('def FifteenEightSevenBoundaryAt',1)[0]))

provider_sources={}
for module,row in plan['accepted_providers'].items():
    path=Path(row['source']['path'])
    if not path.exists():path=STAGED/Path(*module.split('.')).with_suffix('.lean')
    if not path.exists() and module.endswith('BFifteenEightFamilyReturn'):
        path=SRC/'reference/1518/source.lean'
    text=identity(path,row['source'],'accepted source '+module);provider_sources[module]=text
    check('actual provider imports '+module,imports(text)==row['imports']==plan['graph'][module])
for module,row in plan['pending_parents'].items():
    text=identity(SRC/row['source']['path'],row['source'],'frozen pending source '+module)
    identity(SRC/row['audit']['path'],row['audit'],'frozen pending audit '+module)
    check('frozen pending imports '+module,imports(text)==row['imports']==plan['graph'][module])
    check('frozen pending classification '+module,module not in plan['accepted_providers'] and row['status']=='SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE')
check('exact125accepted2pending2new',len(plan['accepted_providers'])==125 and len(plan['pending_parents'])==2 and len(plan['targets'])==2 and len(plan['graph'])==129)
for context in plan['contexts']:
    order=context['topological_order'];pos={n:i for i,n in enumerate(order)};reachable=set();standard=set()
    def visit(n):
        if n in {'Lean','Std'}:standard.add(n);return
        if n in reachable:return
        reachable.add(n)
        for d in plan['graph'][n]:visit(d)
    visit(context['root'])
    check('exact minimal context '+context['root'],reachable==set(order) and len(order)==len(set(order))==context['p196_nodes'])
    check('actual topological context '+context['root'],all(d in {'Lean','Std'} or d in pos and pos[d]<pos[n] for n in order for d in plan['graph'][n]))
    check('exact standard roots '+context['root'],standard==set(context['standard_imports'])=={'Lean','Std'})
    check('context accepted count '+context['root'],len(reachable&set(plan['accepted_providers']))==context['accepted_provider_count'])
    check('context pending count '+context['root'],len(reachable&set(plan['pending_parents']))==context['pending_parent_count'])

parent0=json.loads(read('reference/61415/dependency_plan.json'))
parent1=json.loads(read('reference/13911/dependency_plan.json'))
for module,row in parent1['providers'].items():
    check('literal124 parent record '+module,plan['accepted_providers'][module]==row)
for module,row in parent0['providers'].items():
    check('literal99 parent source/object identity '+module,all({k:plan['accepted_providers'][module][part][k] for k in ['bytes','sha256','git_blob']}=={k:row[part][k] for k in ['bytes','sha256','git_blob']} for part in ['source','object']))
for d in json.loads(read('api_provenance.json'))['direct_public_dependencies']:
    text=identity(SRC/d['source']['path'],d['source'],'referenced API source '+d['name'])
    wanted=d.get('complete_header',d.get('complete_definition'))
    check('literal referenced full API '+d['name'],wanted in text)
check('no new generic proof copies',re.findall(r'^private theorem (\w+)',core,re.M)==['seven_middle_lt_ten'] and not re.findall(r'^private theorem ',thin,re.M))
check('new scalar keeps all bounds','(bound : E≤18)' in core and '(vbit : v<2)' in core and '(wbit : w<2)' in core and '(order : v≤w)' in core and '(quotient : w=(E+v)/10)' in core)
check('accepted numerical width API reused',core.count('DecimalWidthGrowth.numeric196_width_bounds')==2 and core.count('DecimalQuantitativeMass.decimalLength_of_canonical')==4)
check('width8 physical source carry retained','_=(columnSum s K 3+v)/10 := rfl' in core and 'simpa only [show K-3=4 by omega] using far3' in core)
check('width8 own reflection and far-port collision','have reflected := ad.2.2.2.1 3' in core and 'show n-3=5 by omega,ownLow5' in core)

assessments=json.loads((HERE/'assessments.json').read_text())
report=dict(schema='p196.root101.boundary.independent-source-peer.v1',status='SOURCE_PEER_COMPLETE_NATIVE_PENDING' if all(r['passed'] for r in checks) else 'PEER_CHECK_FAILURE',author='/root/issue_frontier',reviewer='/root',independence_qualification='Root assigned width-boundary research and previously contributed to the older61415 mathematics. Frontier authored the new width8 argument, scalar, definitions and formal proofs. Root independently read the whole new source/audit/API; mathematical discussion is disclosed, not claimed absent.',source_packet=pin((SRC/'path_map.json').read_bytes()),plan=pin((SRC/'dependency_plan.json').read_bytes()),checks=checks,passed=sum(r['passed'] for r in checks),failed=sum(not r['passed'] for r in checks),assessments=assessments,provider_import_edges=sum(sum(d.startswith('P196.') for d in r['imports']) for r in plan['accepted_providers'].values()),native_actions=0,provider_object_reads=0,provider_rebuilds=0,provider_replays=0,qualification='Whole source and full type/body review only. Both parent statuses are literal frozen-plan labels;13911 has since passed native gates separately and needs an additive actual acceptance join.61415 and both new boundary modules have not yet been natively accepted by this report. No unbounded width or global P196 result follows from finite boundary exclusions.')
for n,value in [('report.json',report),('public_types.json',types),('expanded_predicates.json',predicates)]:
    (HERE/n).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:report[k] for k in ['status','passed','failed','provider_import_edges']}))
print(json.dumps([r for r in checks if not r['passed']],ensure_ascii=False))
