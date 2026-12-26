#!/usr/bin/env python3
"""Independent integer/carry validation of the saved positive controls.

The N12 control validates individual exterior edges, each with its own cap;
it is not a closed decimal orbit. The base-4 control is a complete returned
uniform-band orbit in base 4 only. No decimal existence result is claimed.
"""
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent

def digs(n,b):
    d=[]
    while n:d.append(n%b);n//=b
    return d or [0]

def value(d,b):
    n=0
    for a in d[::-1]:n=n*b+a
    return n

def source(P,b):
    assert P==P[::-1] and P[0]>0
    d=[0]*len(P)
    for i in range(len(P)//2):
        d[-1-i]=min(b-1,P[i]);d[i]=P[i]-d[-1-i]
    if len(P)%2:
        assert P[len(P)//2]%2==0
        d[len(P)//2]=P[len(P)//2]//2
    assert d[-1]>0 and all(0<=x<b for x in d)
    return value(d,b)

def pairs(n,b):
    ds=digs(n,b)
    return [a+c for a,c in zip(ds,ds[::-1])]

def n12():
    data=json.loads((HERE/'cnf_control_fixed.json').read_text())
    R,L,H=data['rows'],data['low'],data['high'];T=data['period'];K=data['width'];port=data['port']
    columns=0
    for t in range(T):
        g=int(t%4==0);e=int(port[t%len(port)]);r=[];d=[]
        assert (L[t][0],H[t][0],L[t][K],H[t][K])==(0,g,e,1-e)
        for i,c in enumerate(R[t]):
            assert (c+L[t][i])//10==L[t][i+1]
            assert (c+H[t][i+1])//10==H[t][i]
            d.append((c+L[t][i])%10);r.append((c+H[t][i+1])%10)
        for i in range(K):
            assert R[(t+1)%T][i]==d[i]+((1 if i==0 else r[i-1]) if g else r[i])
            columns+=1
        if g:assert r[-1]==9*e
        k=7;C=[18 if e==0 else 0]
        P=R[t]+[9]*k+C+[9]*k+R[t][::-1]
        n=source(P,10);N=n+int(str(n)[::-1]);Q=pairs(N,10)
        assert len(str(N))-len(P)==g
        assert Q[:K]==R[(t+1)%T]
        assert Q[K:K+k-1]==[9]*(k-1)
    return f'N12: {columns} exact local equations; {T} independent decimal one-step controls; fresh cap per edge.'

def uniform4():
    data=json.loads((HERE/'uniform_b4_control.json').read_text())
    b=data['base'];B=data['exterior'];s=data['bands'];g=data['clock'];T=data['period']
    assert b==4
    checks=0
    for m in (1,2,5,20):
        P=B[0]+[s[0]]*m+B[0][::-1];n=source(P,b);gain=0
        assert digs(n,b)!=digs(n,b)[::-1]
        for t in range(2*T):
            ds=digs(n,b)
            assert pairs(n,b)==B[t%T]+[s[t%T]]*(m+gain)+B[t%T][::-1]
            n+=value(ds[::-1],b);gain+=g[t%T]
            assert pairs(n,b)==B[(t+1)%T]+[s[(t+1)%T]]*(m+gain)+B[(t+1)%T][::-1]
            assert digs(n,b)!=digs(n,b)[::-1]
            checks+=1
    return f'Base 4 only: {checks} literal reverse/add transitions; two complete cycles at four starting band lengths.'

if __name__=='__main__':
    print(n12());print(uniform4());print('ALL CONTROL CHECKS PASSED. No decimal Lychrel witness established.')
