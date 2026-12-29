from collections import deque,defaultdict
from pathlib import Path
import json
# previous exact diagnostic definitions, no earlier computations or writes
src=Path('../targeted.py')
if not src.exists():src=Path('../native-output-obligation-split/targeted.py')
# resolve the previous scalar providers at the local layout or repository siblings
p=next(p for p in [Path('../../../candidate-bfs.py'),Path('../native-image-product/candidate-bfs.py'),Path('../../native-image-product/candidate-bfs.py')] if p.exists())
exec(p.read_text().split('root=')[0])
preSrc=next(p for p in [Path('../../make-prebad.py'),Path('../native-maximal-repair/make-prebad.py')] if p.exists()).read_text()
exec(preSrc[preSrc.index('def gen_pre'):preSrc.index('r,t,f=gen_pre')])
r,T,A=gen_pre(ST,SF)
ss=src.read_text()
exec(ss[ss.index('def cell'):ss.index('for round in range(5):')])
def mincert(T,F):
 part=[int(''.join(str(int(x)) for x in f),2) for f in F]
 while True:
  keys={};new=[]
  for i,row in enumerate(T):
   key=(part[i],tuple(part[j] for j in row))
   new.append(keys.setdefault(key,len(keys)))
  if new==part:break
  part=new
 reps={}
 for i,p in enumerate(part):reps.setdefault(p,i)
 U=[[part[j] for j in T[reps[p]]] for p in range(len(reps))];G=[F[reps[p]] for p in range(len(reps))]
 return U,G,part,[reps[p] for p in range(len(reps))]
def target(y):return [[(a,z)!=y for z in range(11)] for a in range(len(T))]
def selector(y,depth,tag):
 V,F,part,reps=mincert(T,target(y)); print(tag,'target',y,'min',len(V),flush=True)
 data={'target':y,'depth':depth,'target_pipeline':{'trans':V,'final':F,'map':part,'repr':reps},'layers':[]}
 for j in range(depth):
  pre=gen_pre(V,F,cap=1000)
  if pre is None:print(tag,'raw state cap unknown at depth',j+1,flush=True);return None
  rows,U,G=pre;V,F,part,reps=mincert(U,G)
  data['layers'].append({'rows':rows,'raw_trans':U,'raw_final':G,'trans':V,'final':F,'map':part,'repr':reps})
  print(tag,'depth',j+1,'raw',len(U),'min',len(V),flush=True)
 print(tag,'profiles for seed/first/second aliases',[(cell(V,w),F[cell(V,w)[0]][cell(V,w)[1]]) for w in [([7],10),([5,0],10),([6,7],10)]],flush=True)
 Path(tag+'.json').write_text(json.dumps(data))
 return V,F
y1=cell(T,([10,1],9));y2=cell(T,([3,9,13],0));print('target cells',y1,y2,flush=True)
a=selector(y1,1,'first')
b=selector(y2,2,'second')
if b:
 V,F=b;z=augment(T,A,V,cap=1000)
 if z:
  U,G=z;g=graph(U,G,cap=25000)
  if g:print('second-only',len(U),g[0],len(g[1]),len(g[2]),g[3],flush=True)
  else:print('second-only graph cap unknown',len(U),flush=True)
if a and b:
 z=augment(T,A,a[0],cap=1000)
 if z:z=augment(*z,b[0],cap=1000)
 if z:
  U,G=z;g=graph(U,G,cap=25000)
  if g:
   print('combined',len(U),g[0],len(g[1]),len(g[2]),g[3],flush=True)
   for x,y in zip(g[3],g[3][1:]):print('combined edge',x,y,g[1][x,y],flush=True)
   if not g[3]:Path('positive.json').write_text(json.dumps({'trans':U,'final':[[(a,z) not in g[2] for z in range(11)] for a in range(len(U))]}))
  else:print('combined graph cap unknown',len(U),flush=True)
 else:print('combined state cap unknown',flush=True)
