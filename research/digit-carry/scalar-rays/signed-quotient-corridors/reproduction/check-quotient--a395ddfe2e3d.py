from collections import Counter
from random import Random

def carries(k,M):
 a=list(map(int,str(k).zfill(M)[::-1]));assert len(a)==M
 c=[0]
 for i in range(M+1): c.append(((a[i] if i<M else 0)+(a[i-1] if i else 0)+c[-1])//10)
 assert c[-1]==0
 return a,c

def test(K):
 N=11*K;s=str(N);L=len(s);M=L-1
 a,c=carries(K,M);q=[int(x)+int(y) for x,y in zip(s,s[::-1])];E=0;e=0
 for z in q:
  e=(z+e)//10;E+=e
 N1=N+int(s[::-1]);s1=str(N1);assert N1%11==0
 K1=N1//11;w=len(s1)-1;d,cc=carries(K1,w);C1=sum(cc)
 b=[0]
 for j in range(M):b.append((a[j]+a[M-1-j]-9*c[M-j]+b[-1])//10)
 B=sum(b);assert E==2*B+C1
 g=len(s1)>L;pal=s1==s1[::-1]
 assert pal==(all(z in (0,11) for z in q) if g else all(z<=9 for z in q))
 if pal and g:assert set(str(K1))<={'0','1'} and str(K1)==str(K1)[::-1] and str(K1)[-1]=='1' and sum(map(int,s))%11==0 and sum(map(int,s1))%4==0 and C1==0
 old=all(x+y>=0 for x,y in zip(b,b[::-1])) and C1>0 and sum(c)>0
 scalar=B>=0 and C1>0 and sum(c)>0
 weak=E>0 and (not g or C1>0)
 assert not old or scalar;assert not scalar or weak;assert not weak or not pal
 return old,scalar,weak,pal,g,B<0

stats=Counter();examples={}
R=Random(19620270101)
for K in list(range(1,200001))+[R.randrange(10**(w-1),10**w) for w in (5,10,20,40,80) for _ in range(2000)]:
 old,scalar,weak,pal,g,neg=test(K)
 stats['total']+=1
 for a,b in zip(('old','scalar','weak','pal','growth','negative_B'),(old,scalar,weak,pal,g,neg)):stats[a]+=b
 if scalar and not old:examples.setdefault('scalar_not_pointwise',K)
 if weak and not scalar and neg:examples.setdefault('weak_negative_B',K)
print(dict(stats));print(examples)
