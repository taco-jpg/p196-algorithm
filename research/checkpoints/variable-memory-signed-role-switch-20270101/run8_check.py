#!/usr/bin/env python3
"""Representative exact checks of symbolic mixed-payload switch, not a search."""
def rev(n): return int(str(n)[::-1])
def T(n): return n+rev(n)
def digits(n,L): return [(n//10**i)%10 for i in range(L)]
def val(d): return sum(x*10**i for i,x in enumerate(d))
def carries(q):
    c=0; out=[]
    for x in q:
        c=(x+c)//10; out.append(c)
    return out
for l in (2,4,6,10,20,40):
    r=2*l+1; m=r+1; X=10**l; R=10**r; B=10*R; Q=B-1; M=R+1
    # Monotone parity stock, single jump and gentler alternative.
    for low in (1,2,3):
        w=[(low if i<l else 7-low) if i%2==0 else 1 for i in range(2*l)]
        W=val(w); v=rev(W); P=R**2+(10*v+7)*R+10*W+1
        assert 11*(10*W+v)==19*(R//10-1)
        n=M*(R**2-R+10*W+9); y=T(T(n)); assert y==11*M*P
        H=M*(11*R//10+11*v+8); assert y==Q*H
        z=T(y); assert z==Q*(2*H-11*X**2)
        assert all(a!=rev(a) for a in (n,T(n),y,z))
        q=[a+b for a,b in zip(digits(y,3*r+2),digits(y,3*r+2)[::-1])]
        c=carries(q); folded=[sum(c[i::m]) for i in range(m)]
        assert folded==[1]*m if low==1 else folded==[0 if i==l else 1 for i in range(m)]
        if low==1:
            f=T(z); E2=(100*X**4*(10*X-1)+90*X**3+X*(X-1))//9
            assert 99*E2==Q*(110*X**3-11*X**2+11*X)
            assert f==2*z-99*E2 and f!=rev(f)
            a,D=divmod(f//Q-1,B)
            assert a==(440*X**2+101*X-10)//90
            assert D==(881*X**2+101*X+35)//9
            assert D>=a and a%10==1 and D%10==5
            assert (a//(10*X))%10==9 and (D//(10*X))%10==0
            assert T(f)%Q!=0
        else: assert T(z)%Q!=0
        print(f'l={l}, low={low}: PASS')
