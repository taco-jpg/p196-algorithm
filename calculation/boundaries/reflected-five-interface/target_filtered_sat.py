#!/usr/bin/env python3
"""Exact U5 exterior CNF with necessary projected target-distance filters."""
import argparse
import functools
import json
import threading
import time
from pathlib import Path
import numpy as np
import root_sat as base

HERE=Path(__file__).resolve().parent
CT,CF=base.CT,base.CF
class TrackEnc(base.Enc):
    def __init__(self,*a,**kw):
        super().__init__(*a,**kw);self.digits=[]
    def varlits(self,n):
        out=super().varlits(n)
        if n==10:self.digits.append(out)
        return out

def digitbits(E,v):
    out=[E.new() for _ in range(4)]
    for d,lit in enumerate(v):
        for b,q in enumerate(out):E.add([-lit,q if d>>b&1 else -q])
    return out

@functools.lru_cache(None)
def distance(word,target):
    d=np.fromfile(HERE/f'distance_{word}_{target}.bin',dtype='<u2')
    finite=d[d<65535]
    return d,int(finite.max())

@functools.lru_cache(None)
def diagram(word,target,remaining):
    dist,_=distance(word,target);keys=np.flatnonzero(dist<=remaining).astype(np.uint64)
    w=len(word);n=2*w+4*word.count('1');order=[];j=0
    for t,g in enumerate(word):
        order.extend([t,w+t])
        if g=='1':order.extend(2*w+4*j+b for b in range(4));j+=1
    perm=np.zeros(len(keys),dtype=np.uint64)
    for i,b in enumerate(order):perm|=((keys>>b)&1)<<(n-1-i)
    layer=np.zeros(1<<n,dtype=np.int32);layer[perm]=1
    nodes=[];offset=2
    for dep in range(n-1,-1,-1):
        unique,inverse=np.unique(layer.reshape(-1,2),axis=0,return_inverse=True)
        ids=[]
        for low,high in unique:
            low,high=int(low),int(high)
            if low==high:ids.append(low)
            else:ids.append(offset);offset+=1;nodes.append((dep,low,high))
        layer=np.asarray(ids,dtype=np.int32)[inverse]
    return order,nodes,int(layer[0])

def add_diagram(E,bdd,inputs):
    order,nodes,root=bdd;values=[CF,CT]
    for dep,low,high in nodes:
        a=inputs[order[dep]];l=values[low];h=values[high]
        if a==CT:q=h
        elif a==CF:q=l
        elif l==h:q=l
        else:
            q=E.new()
            E.add([-q,-a,h]);E.add([-q,a,l])
            E.add([q,-a,-h]);E.add([q,a,-l])
        values.append(q)
    E.add([values[root]])

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--width',type=int,default=24)
    ap.add_argument('--seconds',type=int,default=300);ap.add_argument('--out',required=True)
    ap.add_argument('--solver',default='glucose4');a=ap.parse_args()
    target=json.loads((HERE/'target.json').read_text());T=target['period'];K=a.width;w=4
    start=time.monotonic();base.Enc=TrackEnc
    E,X,L,H,guards=base.build(target,K,a.solver)
    assert len(E.digits)==2*T*K
    highdigits=[[E.digits[2*(t*K+i)+1] for i in range(K)] for t in range(T)]
    bits=[[digitbits(E,highdigits[t][i]) if target['clock'][t]=='1' else None for i in range(K)] for t in range(T)]
    index={}
    for row in json.loads((HERE/'target_distances.json').read_text()):
        for phase in row['phases']:index[phase]=(row['word'],row['target'])
    print(json.dumps(dict(event='base',variables=E.nv,clauses=E.nc,seconds=time.monotonic()-start)),flush=True)
    for cut in range(1,K):
        for s in range(T):
            word,key=index[s];_,maxd=distance(word,key)
            bdd=diagram(word,key,min(K-cut,maxd))
            ts=[(s+j)%T for j in range(w)]
            inputs=[L[t][cut] for t in ts]+[H[t][cut] for t in ts]
            for t in ts:
                if target['clock'][t]=='1':inputs.extend(bits[t][cut-1])
            add_diagram(E,bdd,inputs)
    built=time.monotonic()
    print(json.dumps(dict(event='filtered',variables=E.nv,clauses=E.nc,seconds=built-start,diagrams=diagram.cache_info().currsize)),flush=True)
    timer=threading.Timer(a.seconds,E.S.interrupt);timer.start()
    try:result=E.S.solve_limited(expect_interrupt=True)
    finally:timer.cancel()
    out=dict(status='sat' if result else 'unsat' if result is False else 'unknown',period=T,width=K,
             window=w,clock=target['clock'],required_exterior_guards=guards,solver=a.solver,
             variables=E.nv,clauses=E.nc,build_seconds=built-start,solve_seconds=time.monotonic()-built,
             statistics=E.S.accum_stats(),filter='forward reachable intersection with target distance <= remaining columns',
             validation='no mathematical conclusion')
    if result:
        m=set(E.S.get_model());m.add(CT);m.discard(CF)
        out['rows']=[[next(v for v,literal in enumerate(cell) if literal in m) for cell in row] for row in X]
        out['low']=[[int(v in m) for v in row] for row in L]
        out['high']=[[int(v in m) for v in row] for row in H]
        base.validate(out,target);out['validation']='exact integer equations checked; Lean required'
    Path(a.out).write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('rows','low','high')}),flush=True)
    E.S.delete()

if __name__=='__main__':main()
