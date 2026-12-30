"""Survey the time-68 alias prefix by the exact two-carry prefix relation."""
from probe68 import *
from functools import lru_cache
import json
from pathlib import Path

@lru_cache(None)
def rows(w):
    return sorted(set(tuple(p) for p in pull(w)))
def survey():
    raw={}
    for i in range(19):
        raw[i]=[]
        for j in range(19):
            layer={(10,14,3,4,14,i,j)}
            for d in range(1,23):
                layer={t for w in layer for t in rows(w)}
                if not layer or len(layer)>300:break
            raw[i].append(d if not layer else None)
    return raw
def spread(roots):
    discovered=set()
    levels=[]
    live=set(roots)
    while live:
        levels.append(len(live))
        discovered.update(live)
        live={p for w in live for p in rows(w)}-discovered
        assert len(discovered)<20000
    return discovered,levels
if __name__=='__main__':
    raw=survey()
    Path('survey68.json').write_text(json.dumps(raw,separators=(',',':'))+'\n')
    for i,h in raw.items():print(i,h)
    for key,cond in [('four',lambda i,x:x<=4),('upper',lambda i,x:i>=10),('lower',lambda i,x:i<2),('all',lambda i,x:True)]:
        roots=[(10,14,3,4,14,i,j) for i,r in raw.items() for j,x in enumerate(r) if x and cond(i,x)]
        complete,lv=spread(roots)
        conflicts=[w for w in complete if w[:3]==w[-3:][::-1] and w[3]%2==0]
        print(key,len(roots),len(complete),lv,len(conflicts),conflicts[:6])
