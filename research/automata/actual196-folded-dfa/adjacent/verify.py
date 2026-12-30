"""Replay every complete exchange path by ordinary decimal arithmetic."""
from collections import Counter
from pathlib import Path
import json
import sys
import numpy as np

def step(n):
    return n+int(str(n)[::-1])

def fold(n):
    s=str(n)
    sums=[int(x)+int(y) for x,y in zip(s,s[::-1])][:len(s)//2]
    center=chr(66+int(s[len(s)//2])) if len(s)%2 else 'A'
    return ''.join(chr(97+x) for x in sums)+center

def realize(word):
    # Produce an actual decimal integer. Its outside digits sum to each coefficient.
    pairs=[ord(c)-97 for c in word[:-1]]
    assert pairs and 1<=pairs[0]<=18 and all(0<=x<=18 for x in pairs)
    assert 'A'<=word[-1]<='K'
    front=''.join(str(min(9,x)) for x in pairs)
    end=''.join(str(max(0,x-9)) for x in reversed(pairs))
    center='' if word[-1]=='A' else str(ord(word[-1])-66)
    n=int(front+center+end)
    assert fold(n)==word
    return n

def first_pal(n,d):
    for i in range(d+1):
        n=step(n)
        assert (str(n)==str(n)[::-1])==(i==d)
    return n

def tag(w,k,p):
    return Counter((i%p,w[i:i+k]) for i in range(len(w)-k))

def state(g,w):
    q=0
    for x in w[:-1]:
        q=g[q,ord(x)-96]
    return q

def check():
    data=json.loads(Path('records.json').read_text())
    assert len(data)==89 and __debug__
    if len(sys.argv)>1 and sys.argv[1]=='unpack':
        for key,rows in data.items():
            path=Path(key)
            assert path.parent in (Path('.'),Path('trial'),Path('more')) and path.suffix in ('.log','.out')
            path.parent.mkdir(exist_ok=True)
            path.write_text(''.join(s+'\n' for s in rows))
    fl=[]
    for f in range(1,7):
        fn=Path(f'filter{f}.dfa')
        with fn.open() as file:
            count=int(file.readline())
            g=np.loadtxt(file,dtype=np.int32)
        assert g.shape==(count,20)
        fl.append(g)
    stats=Counter()
    arcs=0
    for name,rows in data.items():
        assert Path(name).read_text()==''.join(s+'\n' for s in rows)
        if name.startswith('try'):
            if name.endswith('out'):
                label,t,d,total,u,v=rows[0].split()
                e=int(name[3])+1
                assert label=='HIT' and len(rows)==1 and tag(u,2,1)==tag(v,2,1)
                assert u[:e]==v[:e] and u[-e-1:]==v[-e-1:]
                first_pal(realize(v),int(d))
            continue
        a=rows[0].split()
        status=a[0]
        stats[status]+=1
        if status!='FOUND':
            assert len(rows)==1 and status in ('BOUNDED','LIMIT')
            continue
        k,e,p,f=map(int,Path(name).stem.split('-'))
        n=196
        prev=0
        for row in rows[1:]:
            t,u,v=row.split()
            t=int(t)
            assert t>prev
            for i in range(t-prev):
                n=step(n)
            assert fold(n)==u and u!=v and len(u)==len(v) and u[-1]==v[-1]
            assert u[:e]==v[:e] and u[-e-1:-1]==v[-e-1:-1]
            assert tag(u,k,p)==tag(v,k,p)
            assert all(state(g,u)==state(g,v) for g in fl[:f])
            assert step(n)%(10**p-1)==step(realize(v))%(10**p-1)
            arcs+=1
            n=realize(v)
            prev=t
        assert prev==int(a[3])
        pal=first_pal(n,int(a[5]))
        print(name,len(rows)-1,'replacements, final integer',n,'palindrome after',int(a[5])+1,'additions',pal)
    assert stats=={'FOUND':26,'LIMIT':30,'BOUNDED':27}
    print('PASS',sum(stats.values()),'searches',dict(stats),arcs,'verified replacements')
if __name__=='__main__':
    check()
