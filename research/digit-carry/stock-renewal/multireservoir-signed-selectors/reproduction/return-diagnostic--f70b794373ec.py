"""Finite exact grammar-return diagnostic, not an exclusion theorem."""
from replay import source,column
from itertools import product
from random import Random

def parse(q):
    if len(q)%2 or q[:2]!=[3,10]:return None
    q=q[:len(q)//2];i=1;out=[]
    while i<len(q):
        if q[i]!=10:return None
        i+=1
        if i>=len(q):return None
        s=0 if q[i]==4 else 1 if q[i]==9 else -1
        if s<0:return None
        i+=1-s;j=i
        while i<len(q) and q[i]==9:i+=1
        a=i-j-s
        if a<1 or i>=len(q) or q[i]!=(14 if s==0 else 3):return None
        i+=1;j=i
        while i<len(q) and q[i]==9:i+=1
        b=i-j-(1-s)
        if b<1:return None
        if s:
            if i>=len(q) or q[i]!=15:return None
            i+=1
        if i>=len(q) or q[i]!=0:return None
        i+=1;out.append((a,b,s))
    return out

R=Random(19620270101)
seeds=[[(a,b,s)] for a,b,s in product(range(1,10),range(1,10),(0,1))]
for m in range(2,7):
    for _ in range(100):
        ls=[(R.randint(1,10),R.randint(1,10)) for _ in range(m)]
        bits=[R.randrange(2) for _ in range(m)]
        seeds.append([(*x,s) for x,s in zip(ls,bits)])
n=0;hits=[];pals=0
for params in seeds:
    q=source(params);assert parse(q)==params
    for t in range(1,181):
        q,_,d=column(q);n+=1
        if d==d[::-1]:pals+=1;break
        p=parse(q)
        if p:hits.append((params,t,p));break
print('seeds',len(seeds),'transitions',n,'palindromic hits',pals,'selector returns',hits)
