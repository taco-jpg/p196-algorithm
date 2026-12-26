#!/usr/bin/env python3
"""Exact periodic finite exterior synthesis for a prescribed neutral-nine port.

L,H are ascending/descending carries at each spatial cut; x are pair
coefficients.  The g=1 row uses the previous column's high digit, retaining
the one-place reverse partner lag.  A model gives an all-nine-padding exact
exterior cycle, not merely a finite integer trajectory.
"""
import argparse,json,time
from pathlib import Path
import z3
from repo_paths import source_repo

def solve(port,period,width,seconds=30,prefix=None):
    T=period; K=width
    E=[int(port[t%len(port)]) for t in range(T)]
    G=[int(t%4==0) for t in range(T)]
    s=z3.SolverFor('QF_BV');s.set(timeout=int(seconds*1000))
    x=[[z3.BitVec(f'x{t}_{i}',6) for i in range(K)] for t in range(T)]
    l=[[z3.BitVec(f'l{t}_{i}',6) for i in range(K+1)] for t in range(T)]
    h=[[z3.BitVec(f'h{t}_{i}',6) for i in range(K+1)] for t in range(T)]
    d=[[z3.BitVec(f'd{t}_{i}',6) for i in range(K)] for t in range(T)]
    r=[[z3.BitVec(f'r{t}_{i}',6) for i in range(K)] for t in range(T)]
    for t in range(T):
        s.add(l[t][0]==0,h[t][0]==G[t],l[t][K]==E[t],h[t][K]==1-E[t])
        for i in range(K+1):
            s.add(z3.ULE(l[t][i],1),z3.ULE(h[t][i],1))
        for i in range(K):
            s.add(z3.ULE(x[t][i],18),z3.ULE(d[t][i],9),z3.ULE(r[t][i],9))
            s.add(x[t][i]+l[t][i]==d[t][i]+10*l[t][i+1])
            s.add(x[t][i]+h[t][i+1]==r[t][i]+10*h[t][i])
            partner=(1 if i==0 else r[t][i-1]) if G[t] else r[t][i]
            s.add(x[(t+1)%T][i]==d[t][i]+partner)
        s.add(x[t][0]!=0)
        if G[t]:s.add(r[t][K-1]==9*E[t])
        if prefix is not None:
            for i,c in enumerate(prefix[t%len(prefix)]):s.add(x[t][i]==c)
    start=time.monotonic();res=s.check();elapsed=time.monotonic()-start
    out=dict(status=str(res),period=T,width=K,port=port,seconds=elapsed)
    if res==z3.sat:
        m=s.model();out['rows']=[[m.eval(c).as_long() for c in row] for row in x]
        out['low']=[[m.eval(c).as_long() for c in row] for row in l]
        out['high']=[[m.eval(c).as_long() for c in row] for row in h]
    if res==z3.unknown:out['reason']=s.reason_unknown()
    return out

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--period',type=int,default=48)
    a.add_argument('--width',type=int,default=80);a.add_argument('--seconds',type=float,default=30)
    a.add_argument('--core',default='even6a');a.add_argument('--out',default='result.json')
    a.add_argument('--root',action='store_true');args=a.parse_args()
    repo=source_repo()
    cert=json.loads((repo/'calculation/bands/neutral-nine/all-length-centre-renewal/cert.json').read_text())
    c=next(c for c in cert['certificates'] if c['name']==args.core)
    prefix=None
    if args.root:
        rows=[list(map(int,l.split())) for l in (repo/'calculation/boundaries/periodic-lattice-centres/data/lat_p12m9.txt').read_text().splitlines()]
        prefix=rows[26:38]
    out=solve(c['ports'],args.period,args.width,args.seconds,prefix)
    Path(args.out).write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ['rows','low','high']}),flush=True)
