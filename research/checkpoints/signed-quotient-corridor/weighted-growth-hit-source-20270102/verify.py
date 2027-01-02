from itertools import product
from collections import defaultdict
S=list(product(range(2),range(2),range(10)))
E={}
for l,h,p in S:
    E[l,h,p]=[(h,H,d,d+9*h) for d in range(10-p) for H in range(2)
              if 0<=d-h+l<=9 and 0<=d-h+H<=9]
def counts(M):
    m=M//2; odd=M%2
    dp={(0,1,0,0):1}
    for i in range(m):
        nxt=defaultdict(int)
        for (l,h,p,r),n in dp.items():
            for L,H,d,q in E[l,h,p]:
                for a in range(max(0,q-9),min(q,9)+1):
                    s=((-1)**i)*(q if odd else 2*a-q)
                    nxt[L,H,d,(r+s)%11]+=n
        dp=nxt
    total=div=0
    for (l,h,p,r),n in dp.items():
        if not odd:
            if l==h and 2*p<=9:
                total+=n; div+=n*(r==0)
        else:
            for d in range(10-p):
                if d%2==h:
                    total+=n
                    div+=n*((r+(-1)**m*((d+9*h)//2))%11==0)
    return total,div
v={s:1 for s in S}
for _ in range(5):
    v={s:1+sum((10-abs(q-9))*v[L,H,d] for L,H,d,q in E[s]) for s in S}
assert all(sum((10-abs(q-9))*v[L,H,d] for L,H,d,q in E[s])<=66*v[s] for s in S)
assert v[0,1,0]==1693246627
assert all(v[l,h,p]>=748464687 for l,h,p in S if l==h and p<=4)
assert all(v[l,h,p]>=42699073*sum(d%2==h for d in range(10-p)) for l,h,p in S)
for M in range(1,7):
    x=y=0
    for n in range(10**(M-1),10**M):
        u=n+int(str(n)[::-1])
        if u<10**M: continue
        z=u+int(str(u)[::-1])
        if str(z)==str(z)[::-1]: x+=1; y+=n%11==0
    c=counts(M); assert c==(x,y),(M,c,x,y)
    print(M,c)
print('large',[(M,counts(M)) for M in (8,10,20,40)])
