from pathlib import Path
import hashlib,json,re

W=Path(__file__).resolve().parent
OLD=Path('/workspace/library-files/p196-root98-six-fourteen-fifteen-source-5c8c105226cc/source/BSixFourteenFifteenReturn.lean')
BOUND=Path('/workspace/library-files/p196-root98-six-fourteen-fifteen-boundary-source-5c8c105226cc/source/BThirteenNineElevenBoundary.lean')
FOURTH=Path('/workspace/library-files/p196-root99-six-fourteen-fifteen-fourth-source-5c8c105226cc/BSixFourteenFifteenFourth.lean')

def identity(data):
    return dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())

def definition(source,name):
    m=re.search(r'^def '+re.escape(name)+r'[^\n]* :=\n([\s\S]*?)(?=\n\n)',source,re.M)
    if not m: raise ValueError(name)
    return m.group(0),m.group(1)

def strengthen(source,old,new,suffix):
    full,rhs=definition(source,old)
    at=rhs.index('\n    ',rhs.index('∃'))
    prefix,body=rhs[:at],rhs[at+1:]
    new_rhs=prefix+'\n    (\n'+body+'\n    ) ∧\n'+suffix
    result='def '+new+' (t n : Nat) (d : Nat → Nat) : Prop :=\n'+new_rhs+'\n\n'
    inverse=dict(old_definition=old,new_definition=new,old_full_definition=full,
        original_prefix=prefix,original_selected_body=body,new_selected_body=body,
        reconstructed_rhs=prefix+'\n'+body,original_rhs=rhs,new_rhs=new_rhs)
    assert inverse['reconstructed_rhs']==rhs
    return result,inverse

source=OLD.read_text();bound=BOUND.read_text()
suffix='''    (carry (columnSum r R) R=1 →
      FifteenEightSevenFourthAt (t-1) R 0 1 r ∧
      (columnSum d n 3=6 ∨ columnSum d n 3=7 ∨ columnSum d n 3=8)) ∧
    (columnSum d n 3=9 →
      carry (columnSum r R) R=0 ∧ R=n ∧ 9≤R ∧ 9≤n ∧
      wordPrefix (columnSum r R) 4=[3,7,7,9] ∧
      carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1)'''
core,inv1=strengthen(source,'SixFourteenFifteenEarlierAt','SixFourteenFifteenFourthSelectedAt',suffix)
(W/'parts/02_core_predicate.lean.txt').write_text(core)
suffix='''    SixFourteenFifteenFourthSelectedAt (t-1) R r ∧
    (l=1 → columnSum r R 3=9 ∧ c=0 ∧ columnSum d n 3=9 ∧ 9≤n)'''
thin,inv2=strengthen(bound,'ThirteenNineElevenBoundaryAt','ThirteenNineElevenFourthSelectedAt',suffix)
(W/'parts/05_thin_predicate.lean.txt').write_text(thin)
modules=[('BSixFourteenFifteenFourthSelected',['01_header','02_core_predicate','03_core_proof']),
    ('BThirteenNineElevenFourthSelected',['04_thin_header','05_thin_predicate','06_thin_proof'])]
sources={}
for name,parts in modules:
    text='\n'.join((W/'parts'/f'{p}.lean.txt').read_text() for p in parts)
    (W/f'{name}.lean').write_text(text)
    sources[name]=identity(text.encode())
for label,p in [('61415',OLD),('13911boundary',BOUND),('fourth',FOURTH)]:
    data=p.read_bytes();(W/'reference'/f'{label}.lean').write_bytes(data)
(W/'definition_inverse.json').write_text(json.dumps([inv1,inv2],indent=2,ensure_ascii=False)+'\n')
(W/'build_result.json').write_text(json.dumps(dict(status='SOURCE_ONLY_UNCOMPILED',sources=sources,old_inputs={str(p):identity(p.read_bytes()) for p in [OLD,BOUND,FOURTH]},native_actions=0,provider_replays=0),indent=2)+'\n')
print(json.dumps(sources,indent=2))
