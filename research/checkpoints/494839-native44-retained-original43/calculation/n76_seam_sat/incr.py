import sys, time
from cnf_model import *
from pysat.solvers import Cadical195
from n76_spec import seamGuards, nextSeam
width=int(sys.argv[1]); Kmax=int(sys.argv[2]); t0phase=int(sys.argv[3]) if len(sys.argv)>3 else 0
Ps=[phase_tables(t) for t in range(76)]
phases=[(t0phase+t)%76 for t in range(Kmax)]
C,Q=build(Kmax,False,width,phases=phases,Ps=Ps)
s=Cadical195()
for cl in C.cl[:C.marks[0]]: s.add_clause(cl)
tot=time.time()
for K in range(1,Kmax+1):
    for cl in C.cl[C.marks[K-1]:C.marks[K]]: s.add_clause(cl)
    t1=time.time()
    r=s.solve()
    dt=time.time()-t1
    if r:
        ms=set(x for x in s.get_model() if x>0)
        Q0=decode(ms,Q,0)
        q=Q0; ok=True
        for i in range(K):
            if not seamGuards((t0phase+i)%76,q): ok=False;break
            q=nextSeam((t0phase+i)%76,q)
        print(f"w={width} t0={t0phase} K={K} SAT {dt:.1f}s replay={ok} Q0={Q0}",flush=True)
    else:
        print(f"w={width} t0={t0phase} K={K} UNSAT {dt:.1f}s  => max survival {K-1}",flush=True)
        break
