from itertools import product
from random import Random
from collections import Counter
import sys
sys.set_int_max_str_digits(0)
def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def pal(n): return n==rev(n)
def T(n):
    assert n%11==0
    M=len(str(n))-1; a=list(map(int,str(n//11).zfill(M)[::-1])); c=[0]; b=[0]
    for i in range(M+1): c.append(((a[i] if i<M else 0)+(a[i-1] if i else 0)+c[-1])//10)
    for i in range(M): b.append((a[i]+a[M-1-i]-9*c[M-i]+b[-1])//10)
    return [b[i]+b[M-i] for i in range(M+1)],sum(c)
def audit(bits):
    p=(0,1)+tuple(bits); p=p+p[::-1]; L=len(p)
    n=int('1'+''.join(str(9*x) for x in p[1:-1])+'0'); assert n%11==10
    y=n
    for j,(lo,hi) in enumerate(((1,2),(3,4),(7,8)),1):
        y=step(y); s=str(y); assert len(s)==L and (int(s[-1]),int(s[0]))==(lo,hi) and y%11==0
        if j==1: d=[8*p[i]+p[i-1] for i in range(1,L-1)]
        elif j==2: d=[6*p[i]+2*p[i-1]+p[i+1] for i in range(1,L-1)]
        else: d=[2*p[i]+4*p[i-1]+3*p[i+1] for i in range(1,L-1)]
        assert s[::-1]==''.join(map(str,[lo]+d+[hi]))
    y=step(y); s=str(y); assert len(s)==L+1 and s[0]=='1' and s[-1]=='5' and not pal(y)
    t,_=T(y); assert set(t)=={0}
    h=[6]+[4*p[i]+7*(p[i-1]+p[i+1])-9*int(p[i-1]+p[i]+p[i+1]>=2) for i in range(1,L-1)]+[6]
    z=step(y); assert z==11*int(''.join(map(str,h))) and len(str(z))==L+1
    hit=pal(z); assert hit==all(a+b<=9 for a,b in zip(h,h[1:])); _,C=T(z); assert hit==(C==0)
    forbidden={'0010','0100','0111','1001','1110','1111'}; ps=''.join(map(str,p)); assert hit==(p[2]==1 and all(ps[i:i+4] not in forbidden for i in range(L-3)))
    return hit
if __name__=='__main__':
    count=hits=0
    for m in range(2,15):
        c=sum(audit(bits) for bits in product((0,1),repeat=m-2)); hits+=c; count+=2**(m-2);print(m,c)
    rng=Random(196)
    for _ in range(300): audit(tuple(rng.randrange(2) for _ in range(rng.randrange(20,1024))))
    print('family audit',count,hits,'random',300)
    targets={}; pred=Counter()
    for m in (2,3):
        for bits in product((0,1),repeat=m-2):
            v='9'+''.join(str(9*b) for b in bits); n=int('1'+v+v[::-1]+'0'); targets[step(n)]=n; pred[n]=0
    pre=Counter()
    for n in range(1,10**6):
        y=step(n)
        if y in targets: assert n==targets[y];pre[y]+=1
        if y in pred: pred[y]+=1
    assert len(pre)==len(targets) and set(pre.values())=={1} and set(pred.values())=={0}
    print('inverse audit',999999,len(targets))
