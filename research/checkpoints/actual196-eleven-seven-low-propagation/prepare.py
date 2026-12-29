from pathlib import Path
import json, re, hashlib, copy

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent/'root-inputs'
def pin(path):
    b=path.read_bytes()
    return {'path':str(path),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(path,value):
    path.write_text(json.dumps(value,indent=2)+'\n')

full=json.loads((BASE/'BASE135_MANIFEST.json').read_text())
bindings={}
for name in ['ElevenSevenLowPropagation','FwdW3SevenRemoval']:
    src=ROOT/(name+'.lean');s=src.read_text()
    ns='P196.Actual196NongrowthAdjacency.'+name
    types=list(re.finditer(r'^theorem\s+(\w+)(.*?) := by',s,re.M|re.S))
    opens='\n'.join(line for line in s.splitlines() if line.startswith('open '))
    audit='import '+ns+'\n\nnamespace P196.Root95Recovery134Audit'+name+'\n'+opens+'\nopen '+ns+'\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
    entries=[]
    for match in types:
        nm,typ=match.group(1),match.group(2)
        if name=='FwdW3SevenRemoval':callers=[]
        elif nm.endswith('four_through_six_impossible'):callers=['k','W','v','d','hW','hvlo','hvhi','hcanon','hprefix']
        else:callers=['k','W','d','hW','hcanon','hprefix']
        entries.append({'name':ns+'.'+nm,'raw_type':typ,'callers':callers})
        audit+='example'+typ+' := by\n  exact '+ns+'.'+nm+(' '+' '.join(callers) if callers else '')+'\n\n'
    if name=='FwdW3SevenRemoval':
        audit+='''example : bad0=[[2,16,15],[5,13,11],[11,7,3]] := rfl
example : bad1=[[2,16,15],[5,13,11],[11,7,3],[5,13,12],[11,7,4]] := rfl
example : bad2=[[2,16,15],[5,13,11],[11,7,3],[5,13,12],[11,7,4],[11,7,5],[11,7,6]] := rfl
example (bad : List (List Nat)) (w : List Nat) :
    blocked bad w=((lookupC Agent124.FwdW3.fset (wordCode w)).isNone || bad.contains w) := rfl
example (bad : List (List Nat)) (w : List Nat) :
    rowCheck bad w=(prefixPredecessors w).all (blocked bad) := rfl
example (bad : List Nat) : countUnremoved bad .empty=0 := rfl
example (bad : List Nat) (c r : Nat) (left right : CodeTree) :
    countUnremoved bad (.node c r left right)=countUnremoved bad left +
      (if bad.contains c then 0 else 1) + countUnremoved bad right := rfl
example (w : List Nat) : retained w=((lookupC Agent124.FwdW3.fset (wordCode w)).isSome && !bad2.contains w) := rfl
example (w p : List Nat) : retainedEdge w p=(retained w && retained p && (prefixPredecessors w).contains p) := rfl

'''
    audit+='end P196.Root95Recovery134Audit'+name+'\n\n'
    audit+='\n'.join('#print axioms '+e['name'] for e in entries)+'\n'
    ap=ROOT/(name+'Audit.lean');ap.write_text(audit)
    bindings[name]={'source':pin(src),'audit':pin(ap),'endpoints':entries}
save(ROOT/'API_BINDINGS.json',bindings)

by={p['module']:p for p in full['providers']};needed=set()
def visit(n):
    if n in needed or n not in by:return
    needed.add(n)
    for dep in by[n]['imports']:visit(dep)
visit('P196.Agent124ForwardInvariant.A124W3Tree')
m=copy.deepcopy(full);m['providers']=[p for p in full['providers'] if p['module'] in needed]
name='FwdW3SevenRemoval';b=bindings[name]
m['targets']=[{'module':'P196.Actual196NongrowthAdjacency.'+name,'kind':'FIRST_NATIVE_FINITE_CERTIFICATE_ONLY',**b}]
m['local_reuse_inputs']['path']='/workspace/scratch/02f47ca1bccf/p196-root93-custody-618/LOCAL_REUSE_INPUTS.json'
assert pin(Path(m['local_reuse_inputs']['path']))['git_blob']==m['local_reuse_inputs']['git_blob']
runtime=Path('/workspace/scratch/02f47ca1bccf/p196-root95-ci/M199-accepted-original/runtime/runtime_manifest.json')
controller=pin(BASE/'accounting_controller.py')
assert controller['git_blob']=='c095a93d649ea71a8e2237e81098730a23c95fbe'
extra={'schema':'p196-local-native-extra-inputs-v1','files':[pin(runtime),b['source'],b['audit']]}
ep=ROOT/'FWD_EXTRA_INPUTS.json';save(ep,extra)
m['local_extra_inputs']=pin(ep)
m['execution_controller']={**controller,'independent_review':'e5ccbf71683f8a5277a44364b391d31b3f047ea2','wall_seconds':900,'cpu_seconds':300,'address_space_bytes':3221225472}
m['source_status']='SOURCE_ONLY_PENDING_DISTINCT_REVIEW_AND_NATIVE'
m['continuation']={'scope':'exact seven-word finite deletion certificate only','no_original_provider_rebuild':True,'no_original_provider_replay':True,'source_only':True}
m['native_retry_policy']='First target attempt after independent source/API review; preserve every original result.'
save(ROOT/'FWD_MANIFEST.json',m)
print(json.dumps({'bindings':{n:{'source':x['source'],'audit':x['audit'],'endpoints':len(x['endpoints'])} for n,x in bindings.items()},'fwd_providers':len(m['providers'])},indent=2))
