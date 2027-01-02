from lift import step,core
from itertools import product
from random import Random

def full_core(k):
 nodes={(a,)+b for a in range(1,19) for b in product(range(19),repeat=k-1)}
 edges=set();traces=[]
 for p in nodes:
  for h,j in product((0,1),repeat=2):
   f=step(p,0,h)
   if f is None:continue
   g=step(f,1,j)
   if g in nodes:edges.add((p,g));traces.append((p,g,h,j,f))
 live,e=core(nodes,edges)
 return live,e,[x for x in traces if x[0] in live and x[1] in live]

def physical(n):
 ds=list(map(int,str(n)[::-1]));m=len(ds);s=[a+b for a,b in zip(ds,ds[::-1])];c=[0];out=[]
 for a in s:
  b,d=divmod(a+c[-1],10);out.append(d);c.append(b)
 if c[-1]:out.append(c[-1])
 result=int(''.join(map(str,out[::-1])))
 assert result==n+int(str(n)[::-1]);assert out==list(map(int,str(result)[::-1]))
 k=min(m//2,len(out)//2,8)
 assert step(tuple(s[:k]),c[-1],c[m-k])==tuple(out[i]+out[-1-i] for i in range(k))
 if len(out)%2:
  mid=len(out)//2
  assert out[mid]==int(str(result)[mid])
 return c[-1]
if __name__=='__main__':
 live,e,tr=full_core(3);print('full 3-pair recurrent core',sorted(live));print('edges',sorted(e));print('carry traces',sorted(tr));assert live=={(8,12,9),(8,13,5),(8,14,8),(8,16,16)};assert e=={((8,12,9),(8,13,5)),((8,13,5),(8,14,8)),((8,14,8),(8,16,16)),((8,16,16),(8,12,9))};assert all(f[0]==17 for p,g,h,j,f in tr)
 r=Random(196);ct=[0,0]
 for _ in range(20000):
  m=r.randrange(6,100);n=r.randrange(10**(m-1),10**m);ct[physical(n)]+=1
 print('ordinary integer and carry prefix/center checks',sum(ct),'F/G',ct)
