"""Reproducible finite diagnostic; Lean acceptance is a separate recorded gate."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,re
ROOT=Path(__file__).resolve().parent
manifest=json.loads((ROOT.parent/'root-inputs'/'BASE135_MANIFEST.json').read_text())
pins={p['module']:p for p in manifest['providers']}
names=['A124W3Data000','A124W3Data001','A124W3Tree']
bodies={};keys=[]
for name in names:
    row=pins['P196.Agent124ForwardInvariant.'+name]['source']
    b=Path(row['path']).read_bytes()
    assert len(b)==row['bytes'] and hashlib.sha256(b).hexdigest()==row['sha256']
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==row['git_blob']
    bodies[name]=b.decode();keys.extend(map(int,re.findall(r'\.node\s+(\d+)',b.decode())))
assert len(keys)==len(set(keys))==4194
used=re.findall(r'\bleaf\d{4}\b',bodies['A124W3Tree'])
declared=re.findall(r'\bdef\s+(leaf\d{4})\b',bodies['A124W3Data000']+bodies['A124W3Data001'])
assert len(used)==len(set(used))==16 and set(used)==set(declared)
def decode(c):return (c//361-19,(c//19)%19,c%19)
def code(w):
    c=1
    for x in w:c=19*c+x
    return c
def carry(a,z):return (a+z)//10
def low(a,z):return (a+z)%10
@lru_cache(None)
def ng(w,x,y):
    if not w:return ((),)
    return tuple((a,)+s for a in range(19) for z in range(2)
        if carry(a,z)==y and w[0]==low(a,x)+low(a,z)
        for s in ng(w[1:],carry(a,x),z))
@lru_cache(None)
def grow(w,prev,x,y):
    if not w:return ((),) if any(carry(prev,z)==y for z in range(2)) else ()
    return tuple((a,)+s for a in range(19) for z in range(2)
        if carry(prev,z)==y and w[0]==low(a,x)+low(prev,z)
        for s in grow(w[1:],a,carry(a,x),z))
@lru_cache(None)
def predecessors(w):
    result=[s for s in ng(w,0,0) if s and 0<s[0]]
    if w and 0<w[0]<=10:
        a=w[0]+9 if w[0]<=9 else 9
        result.extend((a,)+s for s in grow(w[1:],a,carry(a,0),1))
    return tuple(result)
initial={decode(c) for c in keys}
seeds={(2,16,15),(5,13,11),(11,7,3)}
assert seeds<=initial
remaining=initial-seeds;layers=[sorted(seeds)]
while True:
    remove=sorted(w for w in remaining if not any(p in remaining for p in predecessors(w)))
    if not remove:break
    layers.append(remove);remaining.difference_update(remove)
targets=[(11,0,11),(11,11,0),(9,17,2),(9,17,11),(11,7,12)]
report={'status':'COMPUTATIONAL_DIAGNOSTIC_LEAN_GATE_SEPARATE',
    'source_pins':{n:pins['P196.Agent124ForwardInvariant.'+n]['source'] for n in names},
    'initial_count':len(initial),'layers':layers,'remaining_count':len(remaining),
    'computed_predecessor_fixed_point':True,
    'targets':[{'word':w,'code':code(w),'remaining':w in remaining,
                'remaining_predecessors':[p for p in predecessors(w) if p in remaining]} for w in targets],
    'claim_limit':'Finite abstract diagnostic only; no actual occurrence, remaining invariant, or P196 resolution.'}
(ROOT/'PROPAGATION_RESULT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['initial_count','layers','remaining_count','targets']}))
