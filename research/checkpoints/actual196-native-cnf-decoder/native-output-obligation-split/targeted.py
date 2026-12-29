from pathlib import Path
from collections import defaultdict, deque
src=Path('../make-prebad.py')
if not src.exists(): src=Path('../native-maximal-repair/make-prebad.py')
# Original native row definitions: use direct published scalar source.
candidates=[Path('../../candidate-bfs.py'),Path('../native-image-product/candidate-bfs.py'),Path('../../native-image-product/candidate-bfs.py')]
p=next(p for p in candidates if p.exists())
exec(p.read_text().split('root=')[0])
# Copy the generic preimage BFS exactly, excluding file emission.
source=src.read_text(); exec(source[source.index('def gen_pre'):source.index('r,t,f=gen_pre')])
r,T,A=gen_pre(ST,SF)
def cell(T,w):
 xs,z=w;a=0
 for q in xs:a=T[a][q]
 return a,z
def update(w):
 xs,z=w; q=xs+([] if z==0 else [2*(z-1)])+xs[::-1]
 ds=[];carry=0
 for v in q:
  s=v+carry;ds.append(s%10);carry=s//10
 if carry:ds.append(carry)
 p=[ds[i]+ds[-1-i] for i in range(len(ds)//2)]
 return (p,0 if len(ds)%2==0 else ds[len(ds)//2]+1)
def graph(T,A,cap=25000):
 K=len(T); start=(0,0,0); seen={start:([],[])}; todo=deque([start]);links={}
 while todo:
  i,a,b=todo.popleft(); ins,outs=seen[i,a,b]
  for z in range(11):
   for e,c in finishRows(i,z):
    bp=T[b][e] if e is not None else b
    links.setdefault(((a,z),(bp,c)),((ins,z),(outs+([] if e is None else [e]),c)))
  for q in range(19):
   for j,o in stepRows(i,q):
    p=(j,T[a][q],T[b][o])
    if p not in seen:
     if len(seen)>=cap:return None
     seen[p]=(ins+[q],outs+[o]);todo.append(p)
 rev=defaultdict(list)
 for x,y in links:rev[y].append(x)
 bad={(a,z) for a in range(K) for z in range(11) if not A[a][z]}
 blocked={x:None for x in bad};q=deque(bad)
 while q:
  y=q.popleft()
  for x in rev[y]:
   if x not in blocked:blocked[x]=y;q.append(x)
 seed=cell(T,([7],10))
 chain=[seed]
 if seed in blocked:
  while blocked[chain[-1]] is not None:chain.append(blocked[chain[-1]])
 else:chain=[]
 return len(seen),links,blocked,chain
def minimize(T,F):
 part=[int(''.join(str(int(x)) for x in f),2) for f in F]
 while True:
  keys={}; new=[]
  for i,r in enumerate(T):
   key=(part[i],tuple(part[j] for j in r))
   new.append(keys.setdefault(key,len(keys)))
  if new==part:break
  part=new
 reps={}
 for i,p in enumerate(part):reps.setdefault(p,i)
 return [[part[j] for j in T[reps[p]]] for p in range(len(reps))],[F[reps[p]] for p in range(len(reps))]
def augment(T,A,U,cap=1000):
 ids={(0,0):0}; todo=deque([(0,0)]); tr=[]; fs=[]
 while todo:
  a,b=todo.popleft(); row=[]
  for q in range(19):
   p=(T[a][q],U[b][q])
   if p not in ids:
    if len(ids)>=cap:return None
    ids[p]=len(ids);todo.append(p)
   row.append(ids[p])
  tr.append(row);fs.append(A[a])
 return tr,fs
for round in range(5):
 g=graph(T,A)
 if g is None:print('round',round,'joint cap unknown',len(T));break
 n,links,blocked,chain=g
 print('round',round,'states',len(T),'reached',n,'links',len(links),'blocked',len(blocked),'chain',chain,flush=True)
 if not chain:
  print('POSITIVE candidate')
  Path('candidate.json').write_text(__import__('json').dumps({'trans':T,'final':[[(a,z) not in blocked for z in range(11)] for a in range(len(T))]}));break
 actual=([7],10); mismatch=None
 for x,y in zip(chain,chain[1:]):
  win,wout=links[x,y]; v=update(actual)
  print('edge',x,'->',y,'witness',win,'->',wout,'actual input',actual,'output',v,'actual cell',cell(T,v),flush=True)
  if cell(T,v)!=y:
   mismatch=(y,win,actual,wout,v);break
  actual=v
 if mismatch is None:
  print('actual orbit reached forbidden cell, investigate exact arithmetic!');break
 y,win,actual,wout,v=mismatch
 F=[[ (a,z)!=y for z in range(11)] for a in range(len(T))]
 pre=gen_pre(T,F,cap=3000)
 if pre is None:print('preimage cap unknown');break
 rows,U,B=pre; Umin,Bmin=minimize(U,B)
 print('split target',y,'raw preimage states',len(U),'minimized',len(Umin),'witness/actual preimage target exclusion',Bmin[cell(Umin,win)[0]][win[1]],Bmin[cell(Umin,actual)[0]][actual[1]],flush=True)
 if round==0:
  # Record exact unminimized first split for a small kernel-checkable obligation certificate.
  Path('first-split.json').write_text(__import__('json').dumps({'rows':rows,'trans':U,'final':B,'target':y,'bad':win,'actual':actual,'bad_output':wout,'actual_output':v,'min_trans':Umin,'min_final':Bmin}))
 new=augment(T,A,Umin)
 if new is None:print('augmented state cap unknown');break
 T,A=new
