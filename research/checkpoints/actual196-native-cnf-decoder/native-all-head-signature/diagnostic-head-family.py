"""Small independent multivalued-head diagnostic; not part of Lean proof."""
from pathlib import Path
from functools import reduce
from collections import deque
import os
os.chdir(Path(__file__).resolve().parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0])
def multpre(T,F,cap=1500):
    ids={((0,0),):0}; todo=deque(ids); rows=[]; tr=[]; fs=[]
    while todo:
        s=todo.popleft(); r=[]
        for q in range(19):
            t=tuple(sorted(set((j,T[m][o]) for i,m in s for j,o in stepRows(i,q))))
            if t not in ids:
                if len(ids)>=cap:return None
                ids[t]=len(ids); todo.append(t)
            r.append(ids[t])
        tr.append(r); rows.append(s)
        fs.append(tuple(reduce(int.__or__,(F[T[m][e] if e is not None else m][u]
                         for i,m in s for e,u in finishRows(i,z)),0) for z in range(11)))
    return rows,tr,fs

def multiMin(T,F):
    part=list(dict.fromkeys(F)); part=[part.index(x) for x in F]
    while True:
        ids={}; new=[ids.setdefault((part[i],tuple(part[j] for j in r)),len(ids)) for i,r in enumerate(T)]
        if new==part:break
        part=new
    reps={}
    for i,p in enumerate(part):reps.setdefault(p,i)
    return [[part[j] for j in T[reps[p]]] for p in range(len(reps))],[F[reps[p]] for p in range(len(reps))],part

V=[list(range(1,20))]+[[i]*19 for i in range(1,20)]
F=[(1<<i,)*11 for i in range(20)]
r1,T1,F1=multpre(V,F)
U1,G1,p1=multiMin(T1,F1)
print('depth1 raw/min',len(T1),len(U1),flush=True)
r2,T2,F2=multpre(U1,G1)
U2,G2,p2=multiMin(T2,F2)
print('depth2 raw/min',len(T2),len(U2),flush=True)
z=augment(T,A,U1)
print('base+1',len(z[0]),flush=True)
z=augment(*z,U2)
print('base+1+2',len(z[0]),flush=True)
g=graph(*z,cap=25000)
if g is None: print('graph cap unknown')
else:
    print('graph reachable/links/blocked/seed-chain',g[0],len(g[1]),len(g[2]),g[3])
    for x,y in zip(g[3],g[3][1:]):print(x,y,g[1][x,y])
for w in ([7],[7,9],[7,5],[15],[10,3,15]):
    print('word',w,'depth1',cell(U1,(w,10))[0],'depth2',cell(U2,(w,10))[0])
