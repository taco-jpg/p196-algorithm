from itertools import pairwise
def base(b,W):
    h=str(b-1)
    assert W>=len(h)
    return h+'9'*(W-len(h))+''.join(str(9-int(x)) for x in h)
def sub(n,Q,s,terms):
    d=list(n[::-1])
    for j,a,shift in terms:
        z=str(a*(Q*Q-1))[::-1]; k=s*j+shift
        assert k>=0 and k+len(z)<=len(d)
        assert all(x=='9' for x in d[k:k+len(z)])
        d[k:k+len(z)]=[str(9-int(x)) for x in z]
    return ''.join(d[::-1])
def f(n):
    c=0; out=[]
    for a,b in zip(n[::-1],n):
        c,x=divmod(int(a)+int(b)+c,10);out.append(str(x))
    if c:out.append(str(c))
    return ''.join(out[::-1])
def res(n,d):
    return sum(int(n[max(0,i-d):i]) for i in range(len(n),0,-d))%(10**d-1)
def check(s,L,J,label,expected=None):
    Q=10**s; W=s*L; Js={L-1-j for j in J}; C=J&Js; A=J-C; As=Js-C
    U=sorted(J|Js)
    assert s>=2 and L%4==2 and all(5<=j<=L-6 for j in U)
    assert all(b-a>=6 for a,b in pairwise(U))
    ns=[
      sub(base(Q+1,W),Q,s,[(j,1,0) for j in J]),
      sub(base(11*Q,W),Q,s,[(j,1,0) for j in A]+[(j,10,0) for j in As]+[(j,11,0) for j in C]),
      sub(base(11*(Q+9),W),Q,s,[(j,11,0) for j in A]+[(j,110,0) for j in As|C]),
      sub(base(22*(Q+4),W),Q,s,[(j,209,-1) for j in A]+[(j,209,0) for j in As]+[(j,1199,-1) for j in C])]
    assert all(f(a)==b for a,b in pairwise(ns))
    assert all(n!=n[::-1] and res(n,2*s)==0 for n in ns)
    assert [len(n) for n in ns]==[W+s+1,W+s+2,W+s+2,W+s+2]
    rs=[res(n,4*s) for n in ns]
    if expected is not None:assert [r==0 for r in rs]==expected
    print(label,s,L,len(J),len(C),len(U),[len(n) for n in ns],rs)
def targets(s,retain):
    Q=10**s
    X,Y=((100-Q)//99,(10*Q-10)//99) if s%2==0 else ((44*Q+550)//99,(-440*Q-55)//99)
    B=(19*Q-Q*Q)//2 if retain else 0
    p=5;common=set();exclusive=set()
    def put(count,positive,negative,bank):
        nonlocal p
        r=positive if count>=0 else negative
        for _ in range(abs(count)):
            p+=(r-p)%4;bank.add(p);p+=6
    put(B,0,2,common);put(X-B,0,2,exclusive);put(Y-B,1,3,exclusive)
    L=2*(p+10);L+=(2-L)%4
    return L,common|exclusive|{L-1-j for j in common}
if __name__=='__main__':
    check(2,82,{9,25,56},'mixed-local')
    for s in (2,3):
        L,J=targets(s,False);check(s,L,J,'strict gain',[False,True,False,False])
    L,J=targets(2,True);check(2,L,J,'strict gain/retention',[False,True,True,False])
    p=[None,3,2,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0]
    for h in range(1,19):
        for c in (0,1):
            g=h+c>=10; nxt=1+h%10 if g else 2*h+c
            assert p[nxt]-p[h]>=(1 if g else -1)
