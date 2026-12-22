#!/usr/bin/env python3
"""Independent ordinary-integer checks of variable-width profile edges."""
import json
import random
from pathlib import Path

from profile_cycles import Dynamics

HERE=Path(__file__).resolve().parent


def digits(n, b=10):
    d=[]
    while n:
        d.append(n%b)
        n//=b
    return d or [0]


def number(ds,b=10):
    n=0
    for d in ds[::-1]:
        n=b*n+d
    return n


def source(P,b=10):
    assert P==P[::-1] and P[0]>0
    ds=[0]*len(P)
    for i in range(len(P)//2):
        ds[-1-i]=min(b-1,P[i])
        ds[i]=P[i]-ds[-1-i]
    if len(P)%2:
        assert P[len(P)//2]%2==0
        ds[len(P)//2]=P[len(P)//2]//2
    assert ds[-1]>0 and all(0<=d<b for d in ds)
    return number(ds,b)


def main():
    fixture=json.loads((HERE/'w20_scalar_fixture.json').read_text())
    D=Dynamics(10,fixture['left_rows'][0],[8],[1,0],24)
    rng=random.Random(196)
    count=0
    for t in range(24):
        for cut in range(20):
            q=40+cut
            J=tuple(rng.randrange(19) for _ in range(cut%11))
            if cut==19:
                J=(9,)*17
            s=D.right['rows'][t][0]
            left=fixture['exterior'][t%8]+[D.left['rows'][t][z%20] for z in range(q)]+list(J)
            P=left+[s]*41+left[::-1]
            n=source(P)
            out=n+number(digits(n)[::-1])
            ds=digits(out)
            Q=[u+v for u,v in zip(ds,ds[::-1])]
            nt,new_q,new_J=D.step(t,q,J)
            g=D.clock[t%len(D.clock)]
            new_length=41+g-2*(new_q+len(new_J)-q-len(J))
            assert new_length>0
            out_left=fixture['exterior'][nt%8]+[D.left['rows'][nt][z%20] for z in range(new_q)]+list(new_J)
            target=out_left+[D.right['rows'][nt][0]]*new_length+out_left[::-1]
            assert Q==target,(t,cut)
            assert len(ds)==len(P)+g
            assert ds!=ds[::-1]
            count+=1
    print(f'{count} independent ordinary decimal one-step checks passed across all 24 temporal and 20 spatial phases.')
    print('Fresh source per edge; functional correctness control, not one returned orbit or a Lychrel witness.')


if __name__=='__main__':
    main()
