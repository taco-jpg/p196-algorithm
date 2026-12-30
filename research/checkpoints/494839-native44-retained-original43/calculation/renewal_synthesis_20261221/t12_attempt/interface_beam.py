#!/usr/bin/env python3
"""Positive-only bounded beam search of exact periodic carry interfaces.
No failed beam constitutes an exclusion. Every retained path is a closed
temporal history of the actual folded addition relation.
"""
import argparse,json,time,random
import bandsat as B
a=argparse.ArgumentParser();a.add_argument('--V',required=True);a.add_argument('--N',type=int,default=48);a.add_argument('--beam',type=int,default=200);a.add_argument('--depth',type=int,default=100);a.add_argument('--per-node',type=int,default=300);a.add_argument('--output',required=True);a=a.parse_args()
V=tuple(map(int,a.V.split(',')));N=a.N;g=tuple(int(t%4==0) for t in range(N));start=time.monotonic()
rng=random.Random(1961221)
rows,As,Bs,_,_=B.background(V,g,10)
assert rows[-1]==list(V)
root=((0,)*N,(-1,)*N,tuple(1<<x for x in g),True)

def transitions(st):
 c,xb,A,isroot=st;tab=[]
 for t in range(N):
  line=[]
  for v in range(19):
   ys={}
   for h in (0,1):
    H=(v+h)//10
    if not ((A[t]>>H)&1):continue
    part=(1 if isroot else (xb[t]+H)%10) if g[t] else (v+h)%10
    y=(v+c[t])%10+part
    ys[y]=ys.get(y,0)|(1<<h)
   line.append(ys)
  tab.append(line)
 return tab

def successors(st):
 c,xb,A,isroot=st;tab=transitions(st);yielded=0;choices=[]
 for v0 in range(1 if isroot else 0,19):
  back=[[0]*19 for _ in range(N+1)];back[N][v0]=1
  for t in range(N-1,-1,-1):
   back[t]=[sum(back[t+1][y] for y in tab[t][v]) for v in range(19)]
  if back[0][v0]:choices.append((v0,back,back[0][v0]))
 if not choices:return
 total=sum(z[2] for z in choices);cols=set()
 for attempt in range(min(total,a.per_node)*5):
  r=rng.randrange(total)
  for v0,back,n in choices:
   if r<n:break
   r-=n
  path=[v0]
  for t in range(N):
   r=rng.randrange(back[t][path[-1]])
   for y in tab[t][path[-1]]:
    n=back[t+1][y]
    if r<n:break
    r-=n
   path.append(y)
  col=tuple(path[:-1])
  if col in cols:continue
  cols.add(col)
  new=(tuple((col[t]+c[t])//10 for t in range(N)),tuple(col[t] if g[t] else 0 for t in range(N)),tuple(tab[t][col[t]][col[(t+1)%N]] for t in range(N)),False)
  yield new,col;yielded+=1
  if yielded>=a.per_node or yielded>=total:return

def score(st):
 c,xb,A,isroot=st
 scores=[]
 for r in range(len(V)):
  z=0
  for t in range(N):
   z+=int(c[t]!=As[t][r])
   z+=int(not ((A[t]>>Bs[t][r])&1))
   if g[t]:
    part=1 if isroot else (xb[t]+Bs[t][r])%10
    want=(rows[t][(r-1)%len(V)]+Bs[t][r])%10
    z+=int(part!=want)
  scores.append(z)
 return min(scores),scores.index(min(scores))

front=[(root,())];seen={root};generated=0
for depth in range(1,a.depth+1):
 cand=[]
 for st,path in front:
  for st2,col in successors(st):
   generated+=1
   if st2 in seen:continue
   seen.add(st2);path2=path+(col,);sc,rot=score(st2)
   if sc==0:
    out={'status':'candidate','V':V,'N':N,'width':depth,'rotation':rot,'columns':path2,'generated':generated,'seconds':time.monotonic()-start}
    open(a.output,'w').write(json.dumps(out)+'\n');print(json.dumps(out),flush=True);raise SystemExit
   cand.append((sc,st2,path2))
 cand.sort(key=lambda x:x[0]);elite=cand[:a.beam//2]
 rest=cand[a.beam//2:]
 chosen=elite+rng.sample(rest,min(len(rest),a.beam-len(elite)))
 front=[(st,p) for _,st,p in chosen]
 print(json.dumps({'depth':depth,'generated':generated,'new':len(cand),'kept':len(front),'best_score':cand[0][0] if cand else None,'seconds':time.monotonic()-start}),flush=True)
 if not front:break
open(a.output,'w').write(json.dumps({'status':'no candidate in bounded beam','V':V,'N':N,'depth':depth,'generated':generated,'beam':a.beam,'per_node':a.per_node,'seconds':time.monotonic()-start})+'\n')
