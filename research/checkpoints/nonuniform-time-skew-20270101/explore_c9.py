from collections import deque,Counter
import sys,random
sys.set_int_max_str_digits(0)
def rev(n):return int(str(n)[::-1])
def F(n):return n+rev(n)
def member(n):return n>0 and rev(F(n))==9*n
ROOTS=[(0,1,0,h-1,h-1,1) for h in range(1,10)]
def trans(s,outer=False):
 a,A,c,C,P,Q=s
 for l in range(10):
  if (9*l+c)%10!=Q:continue
  cp=(9*l+c)//10
  for h in range(1 if outer else 0,10):
   if (l+h+a)%10!=P:continue
   ap=(l+h+a)//10
   for Ap in (0,1):
    v=l+h+Ap-10*A
    if not 0<=v<=9:continue
    for Cp in range(9):
     p=9*h+Cp-10*C
     if 0<=p<=9:yield (ap,Ap,cp,Cp,p,v),(h,l)
def close(s):
 a,A,c,C,P,Q=s
 if a==A and c==C and P==Q:yield ''
 for x in range(10):
  if 2*x+a==P+10*A and 9*x+c==Q+10*C:yield str(x)
def generate(pairs,center):
 return int(''.join(str(h) for h,l in pairs)+center+''.join(str(l) for h,l in reversed(pairs)))
def enumerate_widths(maxd):
 def rec(s,pairs):
  for center in close(s):
   if 2*len(pairs)+len(center)<=maxd:
    n=generate(pairs,center)
    assert member(n)
    yield n
  if 2*len(pairs)+2<=maxd:
   for t,pair in trans(s):yield from rec(t,pairs+[pair])
 yield 9
 for root in ROOTS:
  for s,pair in trans(root,True):yield from rec(s,[pair])
def build_graph():
 parents={};Q=deque();edges={};incoming={}
 for r in ROOTS:
  for s,p in trans(r,True):
   if s not in parents:parents[s]=(None,p);Q.append(s)
 while Q:
  s=Q.popleft();edges[s]=list(trans(s))
  for t,p in edges[s]:
   incoming.setdefault(t,[]).append((s,p))
   if t not in parents:parents[t]=(s,p);Q.append(t)
 print('reachable',len(parents),'edges',sum(map(len,edges.values())))
 suffix={s:([],next(iter(close(s)))) for s in parents if list(close(s))};Q=deque(suffix)
 while Q:
  t=Q.popleft()
  for s,p in incoming.get(t,[]):
   if s not in suffix:suffix[s]=([p]+suffix[t][0],suffix[t][1]);Q.append(s)
 edges={s:[(t,p) for t,p in edges[s] if t in suffix] for s in suffix}
 print('live',len(edges),'edges',sum(map(len,edges.values())))
 return parents,edges,suffix
def path_to(s,parents):
 out=[]
 while s is not None:s,p=parents[s];out.append(p)
 return out[::-1]
def path_between(a,b,edges,maxdepth=5):
 if a==b:return []
 Q=deque([(a,[])]);seen={a}
 while Q:
  s,path=Q.popleft()
  if len(path)>=maxdepth:continue
  for t,p in edges[s]:
   if t==b:return path+[p]
   if t not in seen:seen.add(t);Q.append((t,path+[p]))
 return None
def test_family(pref,loop,suf,center,K=150):
 def N(r):return generate(pref+loop*r+suf,center)
 r=8;n=N(r);assert member(n)
 if n==rev(n):return None,[]
 lookup={F(N(r+d)):(d,N(r+d)) for d in range(1,12) if N(r+d)!=rev(N(r+d))}
 cur=n;ret=[]
 for k in range(1,K+1):
  cur=F(cur)
  if cur==rev(cur):break
  if cur in lookup and k>=2:
   d,m=lookup[cur];ok=True
   for rr in (9,11,17):
    t=N(rr)
    for j in range(k):
     if t==rev(t):ok=False;break
     t=F(t)
    if not ok or t==rev(t) or t!=F(N(rr+d)):ok=False;break
   if ok:return (k,d,pref,loop,suf,center),ret
  if k>=2:
   m,rem=divmod(rev(cur),9)
   if rem==0 and m!=rev(m) and F(m)==cur:ret.append((k,m))
 return None,ret
if __name__=='__main__':
 ns=set(enumerate_widths(10))
 print('C9 width<=10',len(ns))
 assert {n for n in ns if n<1000000}=={n for n in range(1,1000000) if member(n)}
 print('complete brute width<=6 PASS')
 rng=random.Random(196);parents,edges,suffix=build_graph();families=[];seen=set()
 for s in edges:
  for t,p in edges[s]:
   path=path_between(t,s,edges,4)
   if path is None:continue
   loop=[p]+path;pref=path_to(s,parents);suf,center=suffix[s]
   key=(tuple(pref),tuple(loop),tuple(suf),center)
   if key not in seen:families.append(key);seen.add(key)
 rng.shuffle(families);print('families',len(families))
 counters=Counter()
 for p,l,s,c in families[:5000]:
  result,ret=test_family(list(p),list(l),list(s),c)
  counters[len(ret)]+=1
  if result:print('CANDIDATE (requires symbolic proof)',result);break
 print('return counts',counters)
