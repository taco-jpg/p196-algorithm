from pathlib import Path
exec(Path('make-prebad.py').read_text().split("r,t,f=gen_pre")[0])
r,t,f=gen_pre(ST,SF)
def augment(T,F,obs,start=0,cap=1000):
 ids={(0,start):0};todo=deque([(0,start)]);tr=[];fs=[]
 while todo:
  a,b=todo.popleft();row=[]
  for q in range(19):
   p=(T[a][q],obs(b,q))
   if p not in ids:
    if len(ids)>=cap:return None
    ids[p]=len(ids);todo.append(p)
   row.append(ids[p])
  tr.append(row);fs.append(F[a])
 return tr,fs
def prune(T,F,cap=25000):
 K=len(T); root=(0,0,0); seen={root:([],[])}; todo=deque([root]);links={}
 while todo:
  i,a,b=todo.popleft();ins,outs=seen[i,a,b]
  for z in range(11):
   for e,u in finishRows(i,z):
    bp=T[b][e] if e is not None else b
    links.setdefault(((a,z),(bp,u)),(ins,outs+([] if e is None else [e])))
  for q in range(19):
   for j,o in stepRows(i,q):
    p=(j,T[a][q],T[b][o])
    if p not in seen:
     if len(seen)>=cap:return ('unknown-cap',K,cap)
     seen[p]=(ins+[q],outs+[o]);todo.append(p)
 from collections import defaultdict
 rev=defaultdict(list)
 for x,y in links:rev[y].append(x)
 badset={(a,z) for a in range(K) for z in range(11) if not F[a][z]}
 blocked={x:None for x in badset};q=deque(badset)
 while q:
  y=q.popleft()
  for x in rev[y]:
   if x not in blocked:blocked[x]=y;q.append(x)
 seed=(T[0][7],10)
 if seed not in blocked:
  Path('passing-split.json').write_text(__import__('json').dumps({'trans':T,'final':[[(a,z) not in blocked for z in range(11)] for a in range(K)]}))
  return ('candidate',K,len(seen),len(links),len(blocked))
 chain=[seed]
 while blocked[chain[-1]] is not None:chain.append(blocked[chain[-1]])
 return ('seed-blocked',K,len(seen),len(links),len(blocked),chain,[(links[x,y],x,y) for x,y in zip(chain,chain[1:])])
for label,obs in [('head=7',lambda b,q: (1 if q==7 else 2) if b==0 else b),('length-mod2',lambda b,q:1-b),('length-mod3',lambda b,q:(b+1)%3),('head exact',lambda b,q:q+1 if b==0 else b),('head=7,length-mod2',lambda b,q:((1 if q==7 else 2) if b//2==0 else b//2)*2+(1-b%2))]:
 z=augment(t,f,obs)
 if z is None:print(label,'unknown observer cap',flush=True);continue
 print(label,prune(*z),flush=True)
