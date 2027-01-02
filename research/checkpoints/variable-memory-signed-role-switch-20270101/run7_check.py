#!/usr/bin/env python3
"""Representative instances of symbolic theorems; no search grid."""
def rev(x): return int(str(x)[::-1])
def T(x): return x+rev(x)
def ds(x,L): return [int(d) for d in str(x).zfill(L)[::-1]]
def val(d): return sum(x*10**i for i,x in enumerate(d))
def normalize(q):
    c=0; a=[]; tape=[]
    for x in q:
        c,y=divmod(x+c,10); a.append(y); tape.append(c)
    assert c==0
    return val(a),tape

def plus_carries(J,r):
    h=len(str(J)); a=ds(J,h)
    q=[(a[i] if i<h else 0)+(a[i-r] if r<=i<r+h else 0) for i in range(r+h)]
    x,c=normalize(q); assert x==(10**r+1)*J
    return c

for r in (4,5,8,22):
    R=10**r; M=R+1
    for W in (1,2,9,12,19, int('1'*(r-1)),int('2'*(r-1)),R//10-1):
        B=10*W+9; v=val(ds(W,r-1)[::-1]); A=v-1; C=8*R//10+W+1; J=R*R+A*R+C
        n=M*(R*R-R+B); x=T(n); y=T(x)
        assert x==10*M*J
        a,cc=ds(A,r),ds(C,r); vv=ds(v,r)
        t=next(i for i,d in enumerate(vv) if d)
        pred=(cc[0]+vv[0]<=10 and all(cc[i]+vv[i]<=9 for i in range(1,r))) if t==0 else (cc[0]>0 and all(cc[i]+vv[i]<=9 for i in range(t,r)))
        assert (y%M==0)==pred
        if pred:
            E=M*(R-10**(r-t))//9
            c=plus_carries(J,r); assert val(c[:-1][::-1])==E
            assert y==M*(10*R*R+(10*(A+val(cc[::-1]))+7)*R+110*W+11)
        print(f'second r={r} W={W} retention={pred} PASS')
    assert T(T(M*(R*R-R+9)))==11*M*(R*R+7*R+1)
    for W in (int('1'*(r-1)),int('1'+'2'*(r-2)),int('2'+'1'*(r-2)),int('2'*(r-1)),int('2'+('12'*r)[:r-2])):
        B=10*W+9; v=rev(W); P=R*R+(10*v+7)*R+10*W+1
        n=M*(R*R-R+B); x=T(n); y=T(x); z=T(y); f=T(z)
        assert y==11*M*P
        assert all(a!=rev(a) for a in (n,x,y))
        if str(W)[0]=='1': assert z%M==99%M
        else:
            assert z==11*M*(2*P-99*R//10)
            assert z% (10*R+1) and z%(10*R-1)
            assert z!=rev(z) and f!=rev(f) and f%M
            d=ds(y,3*r+2); q=[a+b for a,b in zip(d,d[::-1])]; zz,c=normalize(q); assert zz==z
            # T(z) from reversed carry of normalization of symmetric q.
            E=val(c[:-1][::-1]); assert f==2*z-99*E
            assert all(c[i]==0 for i in range(len(c)) if not r+2<=i<=2*r-1)
            assert c[r+2]==1
            assert q[0]-q[r+1]+q[2*r+2]>0
        print(f'third/fourth r={r} W={W} PASS')
