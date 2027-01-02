from random import Random

def rev(n): return int(str(n)[::-1])
def raw(n):
    s=list(map(int,str(n)[::-1])); return [a+b for a,b in zip(s,s[::-1])]
def stock(q):
    w=len(q); k=0
    while k<w//2 and q[w//2-1-k]==18: k+=1
    return 2*k

def check(f,t,d):
    l=f-2*t; Q=10**f; c=10*int(str(d).zfill(l)[::-1])-d; k=11*10**l-c
    Y=11*Q*Q-10**t*c*Q-10**t*k
    E=(Q-1)*(Q+d*10**t+1)
    assert E+rev(E)==Y
    Z=Y+rev(Y); J=Z+rev(Z); W=2*f+2
    a,b=raw(Y),raw(Z)
    assert len(a)==len(b)==W and a[:2]==[1,0] and b[:2]==[2,1]
    assert stock(a)==2*(t-1)
    K=stock(b); assert K in (2*(t-1),2*(t-2))
    if K==2*(t-2): assert b[W//2-1-K//2]==17
    else:
        h=W//2-K//2; x=a[h-1]
        if b[h-1]==16:
            assert x==17, (a,b,x)
            if b[h-2]==17:
                raise AssertionError(('boundary pattern',f,t,d,a,b))
    for e in range(f+1,W+1):
        h=W-e
        for q in (a,b):
            # Necessary two-block complement for ANY same-next alias.
            if h==0:
                assert q != [18]*W
            else:
                assert not (all(x==18 for x in q[h:e]) and
                            all(q[i]+q[h-1-i]==18 for i in range(h)))
        assert J%(10**e-1), (f,t,d,J)
    assert all(n!=rev(n) for n in (E,Y,Z,J))

if __name__=='__main__':
 r=Random(49023); count=0
 for l in range(2,5):
  for d in range(9,10**l,9):
   if d%10==0:continue
   for t in range(2,7):
    check(l+2*t,t,d); count+=1
 for _ in range(20000):
  l=r.randrange(2,90); t=r.randrange(2,40); d=r.randrange(1,10**l//9)*9
  if d%10==0:continue
  check(l+2*t,t,d);count+=1
 print('PASS',count)
