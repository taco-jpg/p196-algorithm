#!/usr/bin/env python3
"""One-hot SAT synthesis of an exact periodic neutral-nine exterior.
Uses the independent repository CNF primitive, but explicitly supplies both
endpoint carries, the leading-one overflow partner, and the upper lag digit.
"""
import sys,json,time,argparse,threading
from pathlib import Path
from repo_paths import source_repo
REPO=source_repo()
sys.path.insert(0,str(REPO/'calculation/decimal_frontier/band-centres/width-eight-census-and-erosion'))
from bandsat import Enc,CT,CF

def build(port,T,K,prefix=None,solver='glucose4'):
    E=Enc(solver=solver); g=[int(t%4==0) for t in range(T)]
    ports=[int(port[t%len(port)]) for t in range(T)]
    X=[]
    for t in range(T):
        row=[]
        for i in range(K):
            if prefix and i<len(prefix[t%len(prefix)]):v=E.const(19,prefix[t%len(prefix)][i])
            else:
                v=E.varlits(19);E.amo(v)
                if t==0:E.add(v)
            row.append(v)
        X.append(row)
    def bit(v):return CT if v else CF
    L=[];H=[];D=[];R=[]
    for t in range(T):
        l=[CF]+[E.new() for _ in range(K-1)]+[bit(ports[t])]
        h=[bit(g[t])]+[E.new() for _ in range(K-1)]+[bit(1-ports[t])]
        ds=[];rs=[]
        for i in range(K):
            d=E.varlits(10);r=E.varlits(10);E.amo(d);E.amo(r)
            for v,x in enumerate(X[t][i]):
                if x==CF:continue
                if v==9:
                    E.add([-x,-l[i],l[i+1]]);E.add([-x,l[i],-l[i+1]])
                    E.add([-x,-h[i+1],h[i]]);E.add([-x,h[i+1],-h[i]])
                elif v<9:E.add([-x,-l[i+1]]);E.add([-x,-h[i]])
                else:E.add([-x,l[i+1]]);E.add([-x,h[i]])
                for a in (0,1):
                    E.add([-x,-l[i] if a else l[i],d[(v+a)%10]])
                    E.add([-x,-h[i+1] if a else h[i+1],r[(v+a)%10]])
            ds.append(d);rs.append(r)
        for i in range(K):
            partner=(E.const(10,1) if i==0 else rs[i-1]) if g[t] else rs[i]
            for a,la in enumerate(ds[i]):
                for b,lb in enumerate(partner):
                    if la!=CF and lb!=CF:E.add([-la,-lb,X[(t+1)%T][i][a+b]])
        E.add([-X[t][0][0]])
        if g[t]:E.add([rs[K-1][9*ports[t]]])
        L.append(l);H.append(h);D.append(ds);R.append(rs)
    return E,X,L,H

def solve(port,T,K,seconds=60,prefix=None,solver='glucose4'):
    start=time.monotonic();E,X,L,H=build(port,T,K,prefix,solver)
    built=time.monotonic();print('built',T,K,E.nv,E.nc,round(built-start,3),flush=True)
    if seconds>0:
        timer=threading.Timer(seconds,E.S.interrupt);timer.start()
        try:res=E.S.solve_limited(expect_interrupt=True)
        finally:timer.cancel()
    else:res=E.S.solve()
    out=dict(status='sat' if res else 'unsat' if res is False else 'unknown',period=T,width=K,
             port=port,vars=E.nv,clauses=E.nc,build_seconds=built-start,solve_seconds=time.monotonic()-built)
    if res:
        m=set(E.S.get_model());m.add(CT);m.discard(CF)
        out['rows']=[[next(i for i,v in enumerate(c) if v in m) for c in row] for row in X]
        out['low']=[[int(v in m) for v in row] for row in L]
        out['high']=[[int(v in m) for v in row] for row in H]
    E.S.delete();return out

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--period',type=int,default=72);ap.add_argument('--width',type=int,default=32)
    ap.add_argument('--seconds',type=float,default=50);ap.add_argument('--core',default='even8a');ap.add_argument('--root',type=int,default=0)
    ap.add_argument('--out',default='cnf_result.json');ap.add_argument('--control',action='store_true');ap.add_argument('--fix-control',action='store_true')
    ap.add_argument('--solver',default='glucose4')
    args=ap.parse_args()
    if args.control:
        port='101010010101';prefix=None
        if args.fix_control:
            rows=[list(map(int,l.split(','))) for l in (REPO/'calculation/decimal_frontier/exterior-roots/chain-one-three-divisibility-reductions/py/n12_wit.txt').read_text().splitlines()]
            rows=rows[3:]+rows[:3];prefix=[row+[9]*(args.width-len(row)) for row in rows]
    else:
        cert=json.loads((REPO/'calculation/new_structures/bands/nine-rail-centre-renewal/cert.json').read_text())
        port=next(c['ports'] for c in cert['certificates'] if c['name']==args.core);prefix=None
        if args.root:
            rows=[list(map(int,l.split())) for l in (REPO/'calculation/decimal_frontier/lattice_kinks/data/lat_p12m9.txt').read_text().splitlines()]
            prefix=[row[:args.root] for row in rows[26:38]]
    try:out=solve(port,args.period,args.width,args.seconds,prefix,args.solver)
    except ValueError as e:out={'status':'unsat-constant-contradiction','error':str(e)}
    Path(args.out).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k not in ['rows','low','high']}),flush=True)
