"""Exact finite controls for the arbitrary-cut flat-burst birth lemma.
The all-parameter proof is in README.md; this script is not an all-time certificate.
"""
from itertools import product
from random import Random


def fold(n):
    d=list(map(int,str(n)))
    return [d[i]+d[-1-i] for i in range(len(d)//2)], (2*d[len(d)//2] if len(d)%2 else None)


def realize(q):
    assert q and 0<q[0]<=18 and all(0<=v<=18 for v in q)
    h=[min(v,9) for v in q]
    l=[v-u for v,u in zip(q,h)]
    return int(''.join(map(str,h+l[::-1])))


def physical(q,c):
    """Independently normalize the full symmetric raw column word (LSD first)."""
    w=q+([] if c is None else [c])+q[::-1]
    d=[]; carry=0
    for v in w:
        a=carry+v; d.append(a%10); carry=a//10
    g=carry
    if g: d.append(g)
    m=len(d)//2
    return [d[i]+d[-1-i] for i in range(m)], (2*d[m] if len(d)%2 else None), g


def texture(bits, extras):
    assert bits and len(extras)==len(bits)-1
    pos=[12]
    for a,b,u in zip(bits,bits[1:],extras):
        assert u>=0
        pos.append(pos[-1]+(13 if a==b else 12)+2*u)
    x=[bits[0]^((pos[0]-1)%2)]
    ds=dict(zip(pos,bits))
    for i in range(1,pos[-1]+13):
        x.append(x[-1] if i in ds else 1-x[-1])
        if i in ds: assert x[-1]==ds[i]
    assert [i for i in range(1,len(x)) if x[i]==x[i-1]]==pos
    return x,pos


def check(k,signs,extras):
    # k extra flats after the first flat; k in 1,2,3.
    bits=[s if k<3 else 1-s for s in signs]
    x,pos=texture(bits,extras)
    p={1:3,2:2,3:1}[k]
    B=32
    pre=[p]+[0]*B+[18]*B+[0]*B
    q=pre+[9*b for b in x]+[0]*B
    n=realize(q); c=None
    assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
    clocks=[]
    for t in range(k+3):
        assert 18 in q
        qq,cc,g=physical(q,c)
        nn=n+int(str(n)[::-1]); assert fold(nn)==(qq,cc)
        assert str(nn)!=str(nn)[::-1]
        assert len(str(nn))-len(str(n))==g
        clocks.append(g)
        n,q,c=nn,qq,cc
        if t==k+1:
            # G output: literal packets and homogeneous nine gaps.
            for i,bit in zip(pos,bits):
                lo={1:[8,2,8],2:[6,6,6],3:[11,14,11]}[k]
                expected=lo if bit==0 else [18-v for v in lo]
                j=len(pre)+i
                assert q[j-1:j+2]==expected,(k,bit,q[j-1:j+2],expected)
            for a,b in zip(pos,pos[1:]):
                assert q[len(pre)+a+2:len(pre)+b-1]==[9]*(b-a-3)
    assert clocks==[0]*(k+1)+[1,0],clocks
    assert c is not None and c%2==0
    assert 18 in q
    for a,b,s,t in zip(pos,pos[1:],signs,signs[1:]):
        expected=9*(2-s-t)
        assert q[len(pre)+a+2:len(pre)+b-1]==[expected]*(b-a-3)
    return len(str(n))


def local_formula_audit():
    # All binary 4-windows for the explicit G formulas.
    for x in product((0,1),repeat=4):
        z=x[1]+x[2]; w=x[0]+x[3]; D=w-z
        for k in (1,2,3):
            A,B={1:(16,1),2:(12,3),3:(4,7)}[k]
            ql=A*x[1]+B*(x[0]+x[2]); qr=A*x[2]+B*(x[1]+x[3])
            yl=int(ql>9); yr=int(qr>9)
            assert ql!=9 and qr!=9
            r=ql+qr-9*(yl+yr)
            assert (r%9==0)==(D==0)
            if k==1: assert r==8*z+w
            if k==2: assert r==6*z+3*w
            if k==3: assert r==11*z+7*w-9*(yl+yr)
    for x in product((0,1),repeat=5):
        if all(x[j]+x[j+3]==x[j+1]+x[j+2] for j in (0,1)):
            assert len(set(x))==1 or all(a!=b for a,b in zip(x,x[1:]))


def grouped(k,groups,payloads):
    B=32; p={1:3,2:2,3:1}[k]
    q=[p]+[0]*B+[18]*B+[0]*B
    gaps=[]
    for (signs,extras),a in zip(groups,payloads):
        q += [a]+[0]*B
        bits=[s if k<3 else 1-s for s in signs]
        x,pos=texture(bits,extras); off=len(q)
        gaps.append([(off+i+2,off+j-1,s,t) for i,j,s,t in zip(pos,pos[1:],signs,signs[1:])])
        q += [9*b for b in x]+[0]*B
    n=realize(q); c=None; cs=[]; clocks=[]
    for t in range(k+3):
        assert 18 in q
        qq,cc,g=physical(q,c); nn=n+int(str(n)[::-1]); assert fold(nn)==(qq,cc)
        assert str(nn)!=str(nn)[::-1]; q,c,n=qq,cc,nn; clocks.append(g)
        if t==k+1:
            for gs in gaps:
                residues={sum(q[:i])%9 for a,b,_,_ in gs for i in range(a,b+1)}
                assert len(residues)==1; cs.append(residues.pop())
    for C,gs in zip(cs,gaps):
        for a,b,s,t in gs:
            assert q[a:b]==[9*(2-s-t)]*(b-a)
            assert all(sum(q[:i])%9==(2*C-s+t)%9 for i in range(a,b+1))
    assert clocks==[0]*(k+1)+[1,0]
    return cs


if __name__=='__main__':
    local_formula_audit()
    count=0; largest=0
    for k in (1,2,3):
        for m in range(1,7):
            for s in product((0,1),repeat=m):
                largest=max(largest,check(k,s,[0]*(m-1)));count+=1
    rng=Random(196)
    for k in (1,2,3):
        for _ in range(50):
            m=rng.randint(2,12); s=[rng.randrange(2) for _ in range(m)];u=[rng.randrange(16) for _ in range(m-1)]
            largest=max(largest,check(k,s,u));count+=1
    print(f'PASS: exact 4/5-bit local audit; {count} actual finite roots, largest final width {largest}, independent decimal addition and full physical normalization agree.')
    rng=Random(1869); count=0
    for k in (1,2,3):
        groups=[([0,0,1,1,0],[1,0,2,3]),([1,1,0,0],[2,1,0]),([0,1,0,1],[0,1,2])]
        base=grouped(k,groups,[0,0,0])
        for j in range(len(groups)):
            for a in range(9):
                ps=[0]*len(groups);ps[j]=a
                v=grouped(k,groups,ps)
                assert v==[(c+(pow(2,k+2,9)*a if i>=j else 0))%9 for i,c in enumerate(base)]
                count+=1
        for _ in range(20):
            want=[rng.randrange(9) for _ in groups];ps=[];delta=0
            for j,w in enumerate(want):
                a=((w-base[j])*pow(pow(2,k+2,9),-1,9)-delta)%9
                ps.append(a);delta+=a
            assert grouped(k,groups,ps)==want
            count+=1
    print(f'PASS: {count} multi-group charge-control roots, including arbitrary matched stock residues.')
