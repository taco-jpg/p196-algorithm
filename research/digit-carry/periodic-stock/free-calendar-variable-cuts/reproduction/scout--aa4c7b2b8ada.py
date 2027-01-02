from search import *
from random import Random
import json
R=Random(196)
trials=int(sys.argv[1]); horizon=int(sys.argv[2]); maxlen=int(sys.argv[3]);K=int(sys.argv[4]);
cycles={};known={};cuts={};seen=0
# Periodic orbit normalization is only for identifying identical cycles, never used to certify a cap.
def orbit(a):
 global seen
 path=[];at={};labels=[]
 for t in range(horizon):
  if a in at:
   r=at[a];rows=path[r:];labs=labels[r:];j=min(range(len(rows)),key=rows.__getitem__);rows=tuple(rows[j:]+rows[:j]);labs=tuple(labs[j:]+labs[:j]);cycles[rows]=labs;result='cycle';break
  if len(a)>maxlen:result='width';break
  if a in known:result=known[a];break
  at[a]=len(path);path.append(a);p=0
  for x in a:p=(x+p)//10
  z=head_step(a,p)
  if z is None:result='invalid';break
  a,g=z;labels.append((g,p))
 else:result='time'
 seen+=len(path)
 # Only proven cycle/invalid outcomes may be cached; a cutoff is not a proof.
 if result in ('cycle','invalid') and len(known)<1000000:known.update((x,result) for x in path)
 cuts[result]=cuts.get(result,0)+1
for j in range(trials):
 h=R.randrange(1,81);a=tuple(R.randrange(19) for _ in range(h));
 if not a[0]:a=(R.randrange(1,19),)+a[1:]
 while a and a[-1]==9:a=a[:-1]
 orbit(a)
 if (j+1)%1000==0:print('trials',j+1,'cycles',len(cycles),'steps',seen,'outcomes',cuts,flush=True)
print('HEAD CYCLES',[(len(rows),min(map(len,rows)),max(map(len,rows)),sum(g for g,p in labs)) for rows,labs in cycles.items()],flush=True)
with open('head_cycles.json','w') as f:json.dump([(rows,labs) for rows,labs in cycles.items()],f)
if not cycles:sys.exit()
B,BS=cap_graph(K);N=len(B)
for rows,labs in cycles.items():
 T=len(labs);done=set();maxpath=0;edges=0
 for i in range(N):
  v=(0,i);at={};path=[]
  while v not in done and v not in at:
   t,j=v;at[v]=len(path);path.append(v);g,p=labs[t];matches=[z for z,gg,pp in B[j] if (gg,pp)==(g,p)];assert len(matches)<=1
   if not matches:break
   v=((t+1)%T,matches[0]);edges+=1
  else:
   if v in at:
    cyc=path[at[v]:];data=[(rows[t],BS[j],*labs[t]) for t,j in cyc];print('JOIN',data,flush=True);print('GAIN',sum(audit(*x) for x in data),flush=True);sys.exit()
  done.update(path);maxpath=max(maxpath,len(path))
 print('head cycle cap join excluded for K',K,'T',T,'edges',edges,'longest path',maxpath,flush=True)
