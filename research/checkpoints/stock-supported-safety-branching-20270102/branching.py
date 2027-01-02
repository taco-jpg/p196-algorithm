"""Two independent stocks, exact safety including stock-only mismatches.
Reproduction: copy reproduce.py from sibling virtual-multistock-ancestral-renewal-20270102 (commit 67d0480b2e6d4ac04feb0969ff0de96a5aa55724) into this directory as prior.py.
Run python3 branching.py. This is an exploratory beam, not an exhaustive exclusion.
"""
from prior import ar, tile, canonical, fold
from itertools import product
from collections import Counter
from random import Random

def expand(q,cs,ws,k):
 out=();pos=0
 for i,w,n in zip(cs,ws,k):
  assert n>=0
  out+=q[pos:i]+w*n;pos=i
 return out+q[pos:]

def guard(st,gs):
 q,c,cs,ws=st;out=();pos=0;new=[]
 for i,w,(a,b) in zip(cs,ws,gs):
  out+=q[pos:i]+w*a;new.append(len(out));out+=w*b;pos=i
 return out+q[pos:],c,tuple(new),ws

def emitted(w,l,h,g):
 u=[];v=[]
 for a in w:l,d=divmod(a+l,10);u.append(d)
 for a in w[::-1]:h,d=divmod(a+h,10);v.append(d)
 v=v[::-1]
 return u,v[-1:]+v[:-1] if g else v

def info(st):
 q,c,cs,ws=st
 out,c1,L,H,v,g,safe=ar(q,c)
 ww=tuple(tile(w,L[i],H[i],g,v[i-1]) for i,w in zip(cs,ws))
 if None in ww:return None
 bad=[]
 for j,(i,w) in enumerate(zip(cs,ws)):
  u,b=emitted(w,L[i],H[i],g)
  if u!=b:bad.append(j)
 return (out,c1,cs,ww),safe,tuple(bad),g

def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def dom(a,b):return all(x>=y for x,y in zip(a,b))

def rewrites(st):
 q,c,cs,ws=st
 for j,(i,w) in enumerate(zip(cs,ws)):
  lo=cs[j-1]+1 if j else 1;hi=cs[j+1]-1 if j+1<len(cs) else len(q)-1;p=len(w)
  for d in (-1,1):
   k=i+d
   if lo<=k<=hi and (q[i-1]==w[-1] if d<0 else q[i]==w[0]):
    ns=list(cs);nw=list(ws);ns[j]=k;nw[j]=w[-1:]+w[:-1] if d<0 else w[1:]+w[:1]
    yield (q,c,tuple(ns),tuple(nw)),(0,0)
  for a,b in ((i-p,i),(i,i+p)):
   if a<lo or b>hi or q[a:b]!=w:continue
   ns=tuple(x if k<j else a if k==j else x-p for k,x in enumerate(cs))
   yield (q[:a]+q[b:],c,ns,ws),tuple(int(k==j) for k in range(2))

def closure(st):
 todo=[(st,(0,0))];seen=set()
 while todo:
  x,d=todo.pop()
  if (x,d) in seen:continue
  seen.add((x,d));yield x,d
  for y,e in rewrites(x):todo.append((y,plus(d,e)))

def edges(st):
 seen=set()
 for gs in product(((0,0),(1,0),(0,1),(1,1)),repeat=2):
  m=guard(st,gs);s=info(m)
  if s is None:continue
  raw,safe,bad,g=s
  if not safe and not bad:continue
  debt=tuple(sum(a) for a in gs)
  for witness in ((None,) if safe else bad):
   req=tuple(x+int(j==witness) for j,x in enumerate(debt))
   for y,credit in closure(raw):
    rec=(y,tuple(a-b for a,b in zip(credit,debt)),req,g)
    if rec not in seen:seen.add(rec);yield rec

def controls():
 rng=Random(315211);cnt=Counter();example=None
 for t in range(400):
  q=(rng.randrange(1,19),)+tuple(rng.randrange(19) for _ in range(rng.randrange(4,10)))
  cs=tuple(sorted(rng.sample(range(1,len(q)),2)));ws=tuple(tuple(rng.randrange(19) for _ in range(rng.randrange(1,4))) for _ in cs);st=(q,rng.choice([None,*range(10)]),cs,ws)
  for gs in product(((0,0),(1,0),(0,1),(1,1)),repeat=2):
   m=guard(st,gs);s=info(m)
   if s is None:continue
   raw,safe,bad,g=s;cnt['transparent']+=1
   for k in ((0,0),(1,0),(0,1),(1,1),(3,5)):
    n=canonical(expand(m[0],m[2],m[3],k),m[1]);z=n+int(str(n)[::-1]);pred=safe or any(k[j]>0 for j in bad)
    assert fold(z)==(expand(raw[0],raw[2],raw[3],k),raw[1]);assert len(str(z))-len(str(n))==g;assert (str(z)!=str(z)[::-1])==pred;cnt['arithmetic']+=1
    if not safe and pred:cnt['stock_only_safe']+=1;example=example or (m,k,n,z,bad)
  for y,d in closure(st):
   for k in ((0,0),(2,3)):
    assert expand(st[0],st[2],st[3],k)==expand(y[0],y[2],y[3],plus(k,d));cnt['rewrite_checks']+=1
 print('controls',dict(cnt),'stock-only example',example,flush=True)
 assert (cnt['transparent'],cnt['arithmetic'],cnt['rewrite_checks'],cnt['stock_only_safe'])==(1573,7865,934,24)

def search():
 start=((6,5,15,11,10,10,11,10,10,7),None,(3,6),((11,10),(11,10)))
 beam=[(start,(0,0),(0,0),())];cnt=Counter();best=None
 for t in range(16):
  groups={}
  for st,gain,req,path in beam:
   for y,d,r,g in edges(st):
    cnt['edges']+=1;ng=plus(gain,d);nr=tuple(max(a,b-c) for a,b,c in zip(req,r,gain))
    if len(y[0])>20:cnt['width_pruned']+=1;continue
    hist=path+((st,gain,d,r,g),)
    for old,og,*_ in hist:
     if y==old and dom(ng,og):print('NONDEPLETING RETURN',start,hist,y,ng,nr,flush=True);return
    a=(y,ng,nr,hist);group=groups.setdefault(y,[])
    if any(dom(b[1],ng) and dom(nr,b[2]) for b in group):continue
    group[:]=[b for b in group if not (dom(ng,b[1]) and dom(b[2],nr))];group.append(a)
  ranked=sorted((a for group in groups.values() for a in group),key=lambda a:(len(a[0][0]),-min(a[1]),-sum(a[1]),sum(a[2])))
  cnt['beam_pruned']+=max(0,len(ranked)-24);beam=ranked[:24]
  if not beam:break
  b=beam[0];print('depth',t+1,'unique',len(groups),'beam',len(beam),'best',b[:3],flush=True)
  if min(b[1])>0:best=(t+1,b)
 print('search',dict(cnt),'best positive',best,flush=True)
 if best:
  t,(end,gain,req,hist)=best
  for k in (req,plus(req,(2,5)),plus(req,(8,3))):
   x=canonical(expand(start[0],start[2],start[3],k),start[1])
   for _ in hist:x+=int(str(x)[::-1]);assert str(x)!=str(x)[::-1]
   assert fold(x)==(expand(end[0],end[2],end[3],plus(k,gain)),end[1])
  print('physical replay',3*t,'clocks',flush=True)
if __name__=='__main__':controls();search()
