import sys, time
from cnf_model import *
from pysat.solvers import Cadical195
width=int(sys.argv[1]); Kmax=int(sys.argv[2]); par=int(sys.argv[3]); tlim=float(sys.argv[4])
Ps=[phase_tables(t) for t in range(76)]
res={}
for t0 in range(par,76,2):
    phases=[(t0+t)%76 for t in range(Kmax)]
    C,Q=build(Kmax,False,width,phases=phases,Ps=Ps)
    s=Cadical195()
    for cl in C.cl[:C.marks[0]]: s.add_clause(cl)
    last=0; status='?'
    T0=time.time()
    for K in range(1,Kmax+1):
        for cl in C.cl[C.marks[K-1]:C.marks[K]]: s.add_clause(cl)
        if time.time()-T0>tlim: status='timeout'; break
        r=s.solve()
        if r: last=K
        else: status='UNSAT'; break
    print(f"w={width} t0={t0} S={last} {status} {time.time()-T0:.1f}s",flush=True)
