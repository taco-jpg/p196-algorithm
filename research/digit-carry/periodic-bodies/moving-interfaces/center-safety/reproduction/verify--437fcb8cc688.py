# Standalone verification, independent of the cap search.
import random
G=[0,1]*6
C=[(9,2,10,8,1),(18,5,0,17,2),(18,14,5,8,10),(18,9,11,17,0)]
def cyclic(w,g):
 p=len(w); j=next(i for i,x in enumerate(w) if x!=9); L=[0]*p; H=[0]*p; l=[0]*p;v=[0]*p;c=w[j]//10
 for k in range(1,p+1):
  i=(j+k)%p; L[i]=c;c,l[i]=divmod(w[i]+c,10)
 c=w[j]//10
 for k in range(1,p+1):
  i=(j-k)%p;c,v[i]=divmod(w[i]+c,10);H[i]=c
 return tuple(l[i]+v[(i-g)%p] for i in range(p)),L,H,l,v

def carry_cap(q,c,L):
 lo=[];hi=[]
 for a in q:L,d=divmod(a+L,10);lo.append(d)
 if c is not None:L,d=divmod(2*c+L,10);mid=d
 else:mid=None
 for a in q[::-1]:L,d=divmod(a+L,10);hi.append(d)
 return lo,hi[::-1],mid,L

def certify():
 w=(0,9,9);i=2;c=None
 for t,g in enumerate(G):
  q=C[t%4];w1,L,H,l,v=cyclic(w,g);lo,hi,mid,h=carry_cap(q,c,L[i]);assert h==H[i]
  if not g:
   pairs=list(zip(lo,hi));c1=mid
  elif c is None:
   pairs=list(zip(lo,[v[(i-1)%3]]+hi[:-1]));c1=hi[-1]
  else:
   assert lo[0]==l[i] # newly uncovered bulk column remains exact
   pairs=list(zip(lo[1:]+[mid],hi));i=(i+1)%3;c1=None
  assert tuple(a+b for a,b in pairs)==C[(t+1)%4]
  assert any(a!=b for a,b in pairs)
  print(t,'center',c,'->',c1,'pairs',pairs)
  w=w1;c=c1
 assert (w,i,c)==((0,9,9),2,None)

def fold(s):
 m=len(s)//2;return tuple(int(s[i])+int(s[-1-i]) for i in range(m)),int(s[m]) if len(s)%2 else None

def raw(q,c):
 a=[min(9,x) for x in q];b=[x-y for x,y in zip(q,a)]
 return ''.join(map(str,a))+('' if c is None else str(c))+''.join(map(str,b[::-1]))

def physical():
 # The finite-horizon backwards search found this actual prefix for FGFG.
 ntests=0
 for k in range(1,101):
  q=(7,9,9)+(0,9,9)*k+(0,9)+C[0];s=raw(q,None);assert s!=s[::-1]
  for t,g in enumerate(G[:4]):
   z=str(int(s)+int(s[::-1]));assert len(z)-len(s)==g;Q,c=fold(z)
   assert Q[-5:]==C[(t+1)%4];assert c==[None,2,5,None][t]
   assert z!=z[::-1];s=z;ntests+=1
 print('physical family ordinary integer steps',ntests)

def random_verify():
 rng=random.Random(196);count=0;types=[0,0,0]
 for _ in range(30000):
  n=rng.randint(8,100);s=str(rng.randint(1,9))+''.join(str(rng.randrange(10)) for _ in range(n-1));q,c=fold(s);lo,hi,mid,h=carry_cap(q,c,0)
  z=str(int(s)+int(s[::-1]));assert len(z)-len(s)==h;Q,c1=fold(z)
  if not h: pairs=list(zip(lo,hi));cc=mid;types[0]+=1
  elif c is None:pairs=list(zip(lo,[1]+hi[:-1]));cc=hi[-1];types[1]+=1
  else:pairs=list(zip(lo+[mid],[1]+hi));cc=None;types[2]+=1
  assert Q==tuple(a+b for a,b in pairs) and cc==c1
  assert all((int(z[-1-i]),int(z[i]))==p for i,p in enumerate(pairs));count+=1
 print('ordinary integer carry/center comparisons',count,'F/G-even/G-odd',types)
if __name__=='__main__':certify();physical();random_verify()
