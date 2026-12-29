"""Pure reuse of the exact accepted13911 authority for the identical124 suppliers."""
from types import ModuleType
import json
def normal(p):return {k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')}
def prefix_refs(v):
    if isinstance(v,dict):return {k:('input/inherited13911/'+x if k=='relative_path' else prefix_refs(x)) for k,x in v.items()}
    if isinstance(v,list):return [prefix_refs(x) for x in v]
    return v
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
    a=C['provider_authority'];D=W/'input/inherited13911'
    need(a['inherited_root']=='input/inherited13911' and a['accepted_dependency_rebuilds']==a['accepted_dependency_replays']==0,'inherited124 scope differs')
    originals={}
    expected={'config':'3d4c295719b22ac99f77db54ff96e565fc794359','manifest':'d561ad0d717af27a9c63a05267f94f4d38626df7','providers':'229dd32db366c84d15c7c408b82d197cf9a7e834','helper':'5b04f1097656b25f5d9b12a327b981afe123fdf4'}
    for key,blob in expected.items():
        r=a[key];p=W/r['relative_path']
        need(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(D.resolve()),'inherited authority path escapes')
        b=p.read_bytes();exact(b,r);need(normal(r)['git_blob']==blob,'literal inherited authority pin differs');originals[key]=b
    oldC=json.loads(originals['config']);oldP=json.loads(originals['providers']);oldM=json.loads(originals['manifest'])
    mf={r['relative_path']:r for r in oldM['files']};need(len(mf)==len(oldM['files']),'original manifest duplicate path')
    for key,rel in [('config','controls/config.json'),('providers','input/providers.json'),('helper','controls/provider_authority.py')]:exact(originals[key],mf[rel])
    for f in oldC['authority_inputs']:
        p=D/f['relative_path'];need(p.is_file() and not p.is_symlink(),'original owned input missing');exact(p.read_bytes(),f)
    need(P['providers']==oldP['providers'] and len(P['providers'])==124,'identical124 full provider rows differ')
    for key in ['runtime','allowed_axioms','limits']:need(C[key]==P[key]==oldC[key]==oldP[key],'inherited runtime/axiom/limit changed')
    need(C['runtime_paths']==oldC['runtime_paths'] and C['original_runtime_manifest']==oldC['original_runtime_manifest'],'inherited runtime binding changed')
    need(normal(C['runtime_manifest'])==normal(oldC['runtime_manifest']),'runtime manifest bytes changed')
    need(C['retained_acceptances']==prefix_refs(oldC['retained_acceptances']),'owned original parent evidence locators differ')
    inherited=ModuleType('_p196352_literal124_authority');inherited.__file__=str(D/'controls/provider_authority.py')
    exec(compile(originals['helper'],inherited.__file__,'exec'),inherited.__dict__)
    r=inherited.verify_provider_authority(oldC,oldP,D,R,L,K,exact,need,sha,pin)
    need(r['status']=='EXACT124_PROVIDER_AUTHORITY_VERIFIED_READ_ONLY' and r['providers']==124,'inherited authority incomplete')
    return dict(status='IDENTICAL124_AUTHORITY_REUSED_READ_ONLY',providers=124,inherited=r,native_actions=0,provider_replays=0,provider_rebuilds=0)
