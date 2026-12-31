"""Six ordered reviewed targets over exact127 accepted providers."""
from pathlib import Path
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent.parent
C=json.loads((W/'controls/config.json').read_bytes())
P=json.loads((W/'input/providers.json').read_bytes())
R=Path(C['ram_stage'])
E=W/'stage'
RT=Path(C['runtime_paths']['root'])
L=Path(C['runtime_paths']['compiler'])
K=Path(C['runtime_paths']['checker'])
U=W/'controls/reference_gate_utility.py'
NAMES=('P196.Direct196Overflow.BFiveNineFiveFourteenSelectedReturn', 'P196.Direct196Overflow.BTenEighteenElevenNineReturn', 'P196.Direct196Overflow.BSixTwoSixThreeObstruction', 'P196.Direct196Overflow.BSixTwoSixSevenReturn', 'P196.Direct196Overflow.BFwdW3LateTwelveThirteenReuse', 'P196.Direct196Overflow.BFwdW3TwelveThirteenReuse')
RETAINED=('P196.Direct196Overflow.BThreeFourNineReturn', 'P196.Direct196Overflow.BTenEighteenZeroNineReturn', 'P196.Direct196Overflow.BSixTwoOneObstruction', 'P196.Direct196Overflow.BOneTenElevenOneReturn', 'P196.Direct196Overflow.BFiveNineFiveFourteenReturn')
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
    need(sha(W/'controls/config.json')=='51cee79e997452b850174e3d24d5e3a05e5bc87eee3e3e806c9a9575cbe3dd29','fixed config changed')
    from ram_guard import verify_ram_stage
    verify_ram_stage(C,W,R,need)
    for p in C['authority_inputs']:exact((W/p['relative_path']).read_bytes(),p)
    need(len(P['providers'])==127 and tuple(t['module'] for t in C['targets'])==NAMES,'fixed six/127 scope changed')
    need(C['limits']==P['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'gate limits changed')
    need(C['runtime']==P['runtime'] and C['allowed_axioms']==P['allowed_axioms']==['propext','Classical.choice','Quot.sound'],'runtime/axiom policy changed')
    need(sha(U)==C['utility']['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9','literal gate utility changed')
    need(tuple(C['retained_acceptances'])==RETAINED and C['accepted_proof_replays']==0,'accepted parent selection changed')
    from provider_authority import verify_provider_authority
    verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin)
    from scope_authority import verify_scope
    verify_scope(C,P,W,NAMES,imports,target_paths,exact,need)

def check_inputs(completed=(),current=None):
    authority()
    need(not R.is_symlink() and not (R/'sources').is_symlink() and not (R/'lib').is_symlink(),'private stage root is symbolic')
    need(not any(p.is_symlink() for root in (R/'sources',R/'lib') for p in root.rglob('*')),'symbolic descendant in private stage')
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
