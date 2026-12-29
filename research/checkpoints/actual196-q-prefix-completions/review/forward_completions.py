#!/usr/bin/env python3
"""Forward checks of explicit completions of the 13 saved edges; no search."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
source = ROOT.parent / "q18r_saved_rows.json"
saved = json.loads(source.read_text())

def carries(q):
    c=[0]
    for x in q:
        c.append((x+c[-1])//10)
    return c

def advance(q):
    c=carries(q)
    d=[(x+c[i])%10 for i,x in enumerate(q)]
    if c[-1]:
        d.append(c[-1])
    return [a+b for a,b in zip(d,reversed(d))]

def digits_for(q):
    assert len(q)%2==0 and q==q[::-1]
    d=[0]*len(q)
    for i in range(len(q)//2):
        low=0 if i==0 else min(q[i],9)
        d[i]=low
        d[-1-i]=q[i]-low
    assert d[-1]>0 and all(0<=x<10 for x in d)
    return d

rows=[]
for qprefix,non_growth,growth in saved['rows']:
    assert not growth
    w=qprefix[4]
    z=w if w<10 else w-9
    for rp in non_growth:
        c=carries(rp)
        assert c[4]==1
        back4=0 if rp[2]==9 else 1
        back5=w+10*(c[5]+back4)-2*rp[4]-c[4]
        assert back5 in [0,1]
        middle=18*back5
        r=rp+[middle,middle]+rp[::-1]
        cr=carries(r)
        q=advance(r)
        cq=carries(q)
        p=advance(q)
        assert cr[-1]==0 and cr[len(r)-5]==back5
        assert len(q)==12 and q[:5]==qprefix
        assert cq[-1]==1 and p[:5]==[9,10,10,9,z]
        assert [cq[i] for i in [1,2,3,4]]==[1,0,0,0]
        assert [cq[len(q)-i] for i in [1,2,3]]==[0,0,0]
        if w==z:
            assert cq[5]==0 and cq[len(q)-4]==0
            if z==9:
                assert cq[len(q)-5]==0
        else:
            assert w==z+9 and cq[5]==1 and cq[len(q)-4]==1
        d=digits_for(r)
        n=sum(x*10**i for i,x in enumerate(d))
        first=n+int(str(n)[::-1])
        second=first+int(str(first)[::-1])
        def folded(n):
            ds=list(map(int,str(n)[::-1]))
            return [a+b for a,b in zip(ds,reversed(ds))]
        assert folded(n)==r and folded(first)==q and folded(second)==p
        rows.append({'r_prefix':rp,'q_prefix':qprefix,'p_prefix':p[:5],
                     'r_middle_pair':[middle,middle],'r_columns':r,'q_columns':q,'p_columns':p,
                     'r_carry5':cr[5],'r_backCarry5':cr[len(r)-5],
                     'q_carry5':cq[5],'q_backCarry5':cq[len(q)-5],
                     'r_seed':n,'q_step':first,'p_step':second})
result={'status':'COMPUTATIONAL_FORWARD_EVIDENCE_NOT_LEAN_VERIFIED',
        'scope':'Every saved local Q-to-R prefix edge has one explicit width-12 canonical R completion satisfying the retained Q-to-P carry profile. No 196-orbit occurrence or older ancestry is asserted.',
        'saved_source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
        'inverse_enumerations':0,'rank_searches':0,'case_count':len(rows),'rows':rows}
(ROOT/'FORWARD_COMPLETIONS.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'case_count':len(rows),
                  'w9_cases':[x for x in rows if x['q_prefix'][4]==9]},indent=2))
