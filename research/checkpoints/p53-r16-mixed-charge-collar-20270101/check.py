#!/usr/bin/env python3
"""Independent integer checks of both ends and saved homogeneous-collar model."""
from solve import L,FIRST,START
from pathlib import Path
import re,random
ROWS=[([11,10],4,[8,7],18),([2,3,0],3,[18,15,16],None),([4,6,1],3,[17,12,14],None),([8,12,3],3,[15,6,10],None),([17,4,8],3,[10,14,1],None),([12,12,18],2,[0,6,6],2),([6,6,17],2,[1,12,12],4),([13,13,14],2,[4,5,5],10),([7,8],4,[10,11],0),([16,15,18],3,[0,3,2],None),([14,12,17],3,[1,6,4],None),([10,6,15],3,[3,12,8],None),([1,14,10],3,[8,4,17],None),([6,6,0],2,[18,12,12],16),([12,12,1],2,[17,6,6],14),([5,5,4],2,[14,13,13],8)]
P53=list(reversed([9,9,12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10]))
def body(t,k):
    a,n,b,c=ROWS[t%16];return a+[9]*(n+k)+b,c

def norm(q,c):
    out=[]
    for x in q:c,y=divmod(x+c,10);out.append(y)
    return out,c

def check_body(t,k,code):
    q,c=body(t,k);g=t%4==0;l,h,z=code//20,(code//10)%2,code%10
    full=q+([] if c is None else [c])+q[::-1]
    D,out=norm(full,l);assert out==h
    a=D[:len(q)];b=D[-len(q):][::-1]
    if not g:y=[x+v for x,v in zip(a,b)];ctr=None if c is None else 2*D[len(q)]
    else:
        y=[x+v for x,v in zip(a,[z]+b[:-1])]
        if c is None:ctr=2*b[-1]
        else:y.append(D[len(q)]+b[-1]);ctr=None
    target,tc=body(t+1,k)
    assert ctr==tc and y[int(t%16 in (4,12)):]==target
    assert any(x>=10 and x!=11 for x in q)
    return y[:int(t%16 in (4,12))]

def check_head():
    q=P53[:]
    for t,p in enumerate(L):
        g=t%4==0;A,l=norm(q,0);br,h=norm(q[::-1],1-p);B=br[::-1]
        assert l==p and h==g and q[0]>0
        if g:assert B[-1]==9*p
        q=[a+b for a,b in zip(A,([1]+B[:-1]) if g else B)]
    assert q==P53

def check_model(path):
    m={name:int(v,2) for name,v in re.findall(r'(\w+) -> #b([01]+)',Path(path).read_text())}
    for t in range(48):
        g=t%4==0;s=t%16 in (4,12);p=L[t%12]
        assert m[f'l_{t}_0']==p and m[f'h_{t}_0']==1-p
        assert m[f'l_{t}_3']==p and m[f'h_{t}_3']==1-p
        if g:assert m[f'z_{t}_0']==m[f'z_{t}_3']==9*(1-p if s else p)
        for i in range(3):
            q=m[f'q_{t}_{i}'];l=m[f'l_{t}_{i}'];h=m[f'h_{t}_{i}'];u=m[f'l_{t}_{i+1}'];v=m[f'h_{t}_{i+1}']
            assert 0<=q<=18 and all(x in (0,1) for x in (l,h,u,v))
            A=q+l-10*u;B=q+v-10*h;assert 0<=A<=9 and 0<=B<=9
            if not g:y=A+B
            elif s:assert A==m[f'z_{t}_{i}'];y=B+m[f'z_{t}_{i+1}']
            else:assert B==m[f'z_{t}_{i+1}'];y=A+m[f'z_{t}_{i}']
            assert y==m[f'q_{(t+1)%48}_{i}']
    return 144

def check_charges():
    # Test local summed formulas on actual integer columns with arbitrary cut data.
    rng=random.Random(196);count=0
    for _ in range(20000):
        w=rng.randrange(1,60);q=[rng.randrange(19) for i in range(w)];l0=rng.randrange(2);hw=rng.randrange(2)
        A,lw=norm(q,l0);br,h0=norm(q[::-1],hw);B=br[::-1]
        z0=rng.randrange(10);zb=rng.randrange(10);E=(-1)**(w-1)
        alt=lambda a:sum((-1)**i*x for i,x in enumerate(a))
        ys=([a+b for a,b in zip(A,B)],[a+b for a,b in zip(A,[z0]+B[:-1])],[a+b for a,b in zip(B,A[1:]+[zb])])
        rhs9=[2*sum(q)+l0-lw+hw-h0+x for x in (0,z0-B[-1],zb-A[0])]
        rhs11=(2*alt(q)+l0+h0+E*(lw+hw),l0-h0+E*(lw-hw)+z0+E*B[-1],h0-l0+E*(hw-lw)+A[0]+E*zb)
        for y,c9,c11 in zip(ys,rhs9,rhs11):assert sum(y)%9==c9%9 and alt(y)%11==c11%11;count+=1
    return count
if __name__=='__main__':
    check_head();print('P53 exterior: 12 exact edges')
    count=0
    for t,opts in enumerate(START):
        for code in opts:
            for k in (0,1,2,5,19,101):check_body(t,k,code);count+=1
    print('R16 exact body/true-center controls:',count,'across',sum(map(len,START)),'frames')
    print('Independent integer checks of SAT stock control:',check_model('model-3-48-0-True.txt'))
    print('Charge identities on random exact normalization columns:',check_charges())
