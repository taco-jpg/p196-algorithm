from back import *

def advance(G,s):
 i,H=s;q,r,C,d=G.S[i];p=G.p;a=len(H);L=2*a+8*p+4;L+=(r-L)%(2*p)
 result=[]
 for n in (L,L+2*p):
  row=G.expand(s,n);D,g=norm(row);D+= (g,) if g else ()
  if D==D[::-1]:result.append(('palindrome',None));continue
  R=(r+g)%(2*p);Q=tuple(d[j]+d[(R-1-j)%p] for j in range(p));out=tuple(x+y for x,y in zip(D,D[::-1]));N=len(out)
  if len(set(Q))==1:result.append(('homogeneous',None));continue
  b=N//2
  assert out[b]==Q[b%p] if N%2 else True
  while b and out[b-1]==Q[(b-1)%p]:b-=1
  # pick smallest guarded cut, without imposing a width ceiling
  for k in range(b,b+p+1):
   HH=out[:k];_,c=norm(HH)
   cc=c;CC={}
   for j in range(p):
    at=(k+j)%p;CC[at]=cc;cc=(Q[at]+cc)//10
   if cc!=c:continue
   j=G.I[Q,R,tuple(CC[z] for z in range(p))];t=(j,HH)
   assert G.canonical(j,HH)==t
   assert G.expand(t,N)==out
   result.append(('ok',t));break
  else:raise AssertionError('no guard')
 assert result[0]==result[1],(s,result)
 return result[0]

def run(p,a,T,maxcap):
 G=Graph(p,0);roots=[]
 for i in range(len(G.S)):
  for b in range(a+1):
   for H in product(range(19),repeat=b):
    s=(i,H)
    if G.canonical(i,H)==s:roots.append(s)
 memo={};counts=Counter();outcome={};maxwidth=0;maxsteps=0;cycles=[]
 for root in roots:
  s=root;path=[];seen=set();why=None
  for t in range(T):
   maxwidth=max(maxwidth,len(s[1]));maxsteps=max(maxsteps,t)
   if s in outcome:why=outcome[s];break
   if s in seen:why='cycle';cycles.append(path[path.index(s):]);break
   if len(s[1])>maxcap:why='cap_limit';break
   seen.add(s);path.append(s)
   if s not in memo:memo[s]=advance(G,s)
   flag,nxt=memo[s]
   if flag!='ok':why=flag;break
   s=nxt
  if why is None:why='time_limit'
  counts[why]+=1
  if why in ('palindrome','homogeneous','cycle'):
   for x in path:outcome[x]=why
 print(json.dumps(dict(p=p,anchor_width=a,roots=len(roots),outcomes=dict(counts),distinct_transitions=len(memo),max_cap=maxwidth,max_steps=maxsteps,cycles=cycles),default=list))
if __name__=='__main__':run(*map(int,sys.argv[1:]))
