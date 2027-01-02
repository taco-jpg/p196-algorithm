#!/usr/bin/env python3
"""Selected symbolic boundary witnesses; no candidate or stride search."""
def rev(n): return int(str(n)[::-1])
def T(n): return n+rev(n)
def raw(n):
    a=list(map(int,str(n)[::-1])); return [x+y for x,y in zip(a,a[::-1])]
for l in (2,4,6,10,20,40):
    X=10**l
    f=(100*X**2-1)*(4400*X**4+1010*X**3+781*X**2+101*X+44)//9
    g=T(f); h=T(g); z=T(h); H=3*l+3; L=2*H
    assert len(str(g))==L-1 and len(str(h))==len(str(z))==L
    assert str(z)[0]=='9' and str(z)[-1]=='8'
    assert all(n!=rev(n) for n in (f,g,h,z))
    q=raw(h)
    assert q[H-1]==4 and q[0]==8
    if l>=4: assert q[H-2]==4
    if l>=6:
        hs='184555'+'5'*(l-5)+'99344'+'4'*(l-5)+'79400'+'0'*(l-4)+'4040'+'0'*(l-4)+'1586'+'4'*(l-2)+'00'+'6'+'5'*(l-3)+'47'
        assert hs==str(h)
        assert q[:l+2]==[8,12,9]+[10]*(l-4)+[11,5,9]
    else:
        assert str(h)=={2:'184996944055860057',4:'184559934794004040158644006547'}[l]
    for d in sorted({1,2,min(3,l),max(1,l//2),l-1,l}):
        s=H-d; j=d-2 if d==l and l>=4 else d-1
        b=2*d-1-j
        assert j>=0 and j<b<2*d and j+2*s<L
        assert q[j+2*s]==q[b] and q[j+s]==4
        A=q[j]+q[b]
        assert sum(q[j::s])==A+4 and sum((-1)**k*x for k,x in enumerate(q[j::s]))==A-4
        assert (A+4)%10 in (1,2,3,4,5)
        assert (A-4)%10 in (3,4,5,6,7)
    assert sum(q[0::H])==12 and q[0]-q[H]==4
    assert q[H-1]==4
    print(f'l={l}: physical widths, block tape, selected residue witnesses PASS')
