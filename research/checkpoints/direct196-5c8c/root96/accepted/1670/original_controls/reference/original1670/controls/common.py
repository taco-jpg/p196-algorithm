"""Fixed1670 authority: exact125 providers, selected private-name repair and completed Root peer."""
from pathlib import Path
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent.parent
C=json.loads((W/'controls/config.json').read_bytes())
P=json.loads((W/'input/providers.json').read_bytes())
P0=json.loads((W/'input/base140.json').read_bytes())
P120=json.loads((W/'input/baseline120.json').read_bytes())
OLD=json.loads((W/'input/original84.json').read_bytes())
R=W/'stage'
RT=Path(C['runtime_paths']['root'])
L=Path(C['runtime_paths']['compiler'])
K=Path(C['runtime_paths']['checker'])
U=W/'controls/reference_gate_utility.py'
NAMES=('P196.Direct196Overflow.BSixteenSevenZero',)
STANDARD=('Lean','Std')
RETAINED=()
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
def need(ok,msg):
    if not ok:raise RuntimeError(msg)
def sha(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def pin(p):
    p=Path(p);b=p.read_bytes()
    return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=git(b))
def exact(b,p):
    need(len(b)==p['bytes'] and hashlib.sha256(b).hexdigest()==p['sha256'] and git(b)==p.get('git_blob',p.get('blob')),'complete byte identity differs')
def imports(b):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)
def relative(n,kind):return ('sources/' if kind=='source' else 'lib/')+n.replace('.','/')+('.lean' if kind=='source' else '.olean')
def target_paths(t):return W/t['source_path'],W/t['audit_path']

def authority():
    need(sha(W/'controls/config.json')=='8140fbaa6c9cdd1f169f6a7b3a012a20f60c9ce716d5a8e522dd1f37b6c25583','fixed config changed')
    for p in C['authority_inputs']:exact((W/p['relative_path']).read_bytes(),p)
    need(all(p==P0['providers'][n] for n,p in P['providers'].items()),'accepted140 base tuple changed')
    need(len(P['providers'])==125 and tuple(t['module'] for t in C['targets'])==NAMES,'fixed1/125 scope changed')
    need(git((W/'input/original84.json').read_bytes())=='dc11f5e6d552993c2923137aa802700d608a3bd8','original84 changed')
    need(set(OLD['providers'])-set(P['providers'])=={'P196.Agent107FoldedTransducer.Agent107TransducerDefs'},'inactive original module differs')
    need(all(P['providers'][n]==p for n,p in OLD['providers'].items() if n in P['providers']),'active original83 tuple changed')
    need(C['standard_runtime_roots']==P['standard_imports']==list(STANDARD),'standard runtime roots differ')
    need(C['limits']==P['limits']==OLD['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'gate limits changed')
    need(C['runtime']==P['runtime']==OLD['runtime'] and C['original_runtime_manifest']==OLD['runtime_manifest'],'original runtime identity changed')
    need(C['allowed_axioms']==P['allowed_axioms']==OLD['allowed_axioms'],'axiom policy changed')
    need(sha(U)==C['utility']['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9','literal utility differs')
    need((C['full_theorem_assertions'],C['definition_signatures'],C['definition_body_assertions'],C['axiom_endpoint_count'] )==(5,0,0,5),'full5/no-predicate accounting changed')
    need(C['execution_owner']=='/root' and C['control_author']=='/root/lean_environment/retained169_scope_check' and C['source_author']=='/root/issue_frontier' and C['source_peer_authors']==['/root'],'authorship changed')
    need(set(C['retained_acceptances'])==set(RETAINED) and C['accepted_proof_replays']==0,'completed provider selection changed')
    from portable_authority import verify_portable_authority
    verify_portable_authority(C,P,P120,OLD,W,R,L,K,exact,need,sha,pin)
    need(P['topological_order']==json.loads((W/'input/repair_packet/dependency_plan.json').read_bytes())['topological_order'],'inherited provider order changed')
    need(C['historical_boundaries']==dict(original84=84,active_original84=83,excluded_original_modules=['P196.Agent107FoldedTransducer.Agent107TransducerDefs'],additional_historical=42,inherited_scoped_native_providers=0,original_historical_gate_count=3,historical_wall_seconds=1210,new_fourth_historical_gate_imputed=False,canonical_adoption_imputed=False),'historical qualifications changed')
    for record in C['source_packet_maps']+C['source_peers']+C['source_packet_payloads']+C['source_peer_payloads']:
        exact((W/record['relative_path']).read_bytes(),record)
    from source_peer import verify_source_peers
    verify_source_peers(C,W,exact,need)

    seen=set();graph={}
    for n in P['topological_order']:
        ds=P['providers'][n]['imports'];need(n not in seen and all(d in seen or d in STANDARD for d in ds),'provider order or external import changed');seen.add(n);graph[n]=ds
    for index,t in enumerate(C['targets']):
        source,audit=target_paths(t);src=source.read_bytes();aud=audit.read_bytes();exact(src,t['source']);exact(aud,t['audit'])
        need(imports(src)==t['imports'] and all(d in seen or d in STANDARD for d in t['imports']) and imports(aud)==[t['module']],'target or audit import changed')
        ns='Direct196Overflow.'+t['module'].rsplit('.',1)[1]
        need(re.findall(r'^namespace (.+)$',src.decode(),re.M)==[ns] and re.findall(r'^end (.+)$',src.decode(),re.M)==[ns],'target namespace inventory changed')
        theorem=[ns+'.'+x for x in re.findall(r'^theorem (\w+)',src.decode(),re.M)];defs=[ns+'.'+x for x in re.findall(r'^def (\w+)',src.decode(),re.M)]
        qualify=lambda x:x.removeprefix('_root_.') if x.removeprefix('_root_.').startswith('Direct196Overflow.') else ns+'.'+x
        inline=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',src.decode(),re.M)];eps=[qualify(x) for x in re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)]
        need(inline==eps==theorem+defs==t['endpoints']==t['source_endpoints'],'complete endpoint order changed')
        need(theorem==t['theorem_endpoints'] and defs==t['definition_endpoints'],'theorem/predicate classification changed')
        full,nd=((5,0),)[index];need((len(theorem),len(defs),t['full_theorem_assertions'],t['definition_signatures'],t['definition_body_assertions'])==(full,nd,full,nd,nd),'full-type/predicate count changed')
        checked=[qualify(x) for x in re.findall(r'#check\s*\(\s*([A-Za-z0-9_.]+)\s*:',aud.decode())]
        examples=[qualify(x) for x in re.findall(r':=\s*\n\s*([A-Za-z0-9_.]+)\b',aud.decode())]
        need(checked==theorem+defs and examples==[],'complete annotated full5 checks changed')
        need(len(re.findall(r'^#check\s*\(',aud.decode(),re.M))==full+nd and len(re.findall(r'^example\b',aud.decode(),re.M))==0 and aud.decode().count(':= rfl')==nd,'full5/no-predicate audit form changed')
        need(not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b',src),'forbidden proof construct')
        graph[t['module']]=t['imports'];seen.add(t['module'])
    needed=set()
    def visit(n):
        if n in STANDARD or n in needed:return
        need(n in graph,'unresolved transitive source');needed.add(n)
        for d in graph[n]:visit(d)
    for n in NAMES:visit(n)
    need(needed==seen==set(graph) and len(graph)==126,'minimal125/126 graph changed')
    need(json.loads((W/'input/dependency_graph.json').read_bytes())==graph,'fixed source graph changed')
    exact((W/'input/source_graph_plan.json').read_bytes(),C['source_graph_plan'])
    plan=json.loads((W/'input/source_graph_plan.json').read_bytes())
    need(plan['graph']==graph and plan['provider_order']==P['topological_order'] and plan['target_order']==list(NAMES) and plan['standard_runtime_roots']==list(STANDARD),'source graph plan changed')

def check_inputs(completed=(),current=None):
    authority()
    need(not R.is_symlink() and not (R/'sources').is_symlink() and not (R/'lib').is_symlink(),'owned stage root is symbolic')
    need(not any(p.is_symlink() for root in (R/'sources',R/'lib') for p in root.rglob('*')),'owned source/object descendant is symbolic')
    need(tuple(completed)==NAMES[:len(completed)],'completed target order changed')
    need(current is None or current==NAMES[len(completed)],'current target is out of order')
    for n,p in P['providers'].items():
        for kind in ('source','object'):
            q=R/relative(n,kind);need(q.is_file() and not q.is_symlink(),'accepted provider missing or symbolic')
            exact(q.read_bytes(),p[kind])
        need(imports((R/relative(n,'source')).read_bytes())==p['imports'],'accepted source imports changed')
    for t in C['targets']:
        exact((R/relative(t['module'],'source')).read_bytes(),t['source'])
        exact((R/t['audit_path']).read_bytes(),t['audit'])
    expected_sources={relative(n,'source') for n in P['providers']}|{relative(n,'source') for n in NAMES}
    actual_sources={str(p.relative_to(R)) for p in (R/'sources').rglob('*') if p.is_file()}
    need(actual_sources==expected_sources,'source context differs')
    expected_objects={relative(n,'object') for n in P['providers']}|{relative(n,'object') for n in completed}
    if current is not None and (R/relative(current,'object')).exists():expected_objects.add(relative(current,'object'))
    actual_objects={str(p.relative_to(R)) for p in (R/'lib').rglob('*') if p.is_file()}
    need(actual_objects==expected_objects,'object context differs')
    need(sha(L)==C['runtime']['compiler_sha256'] and sha(K)==C['runtime']['checker_sha256'],'runtime tool changed')
