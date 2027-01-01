"""Replay the physical bootstrap in alternating-parity-variable-reserve-grammar.md.
No all-time finite physical closure or Lean checking is claimed.
"""
from itertools import groupby
A=(1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2)
C=lambda q:tuple(18-x for x in q)
B=C(A)[::-1]
X=B+(18,)+C(A);Y=C(X)
def step(q,c):
    raw=q+(() if c is None else (c,))+q[::-1]
    ds=[];carry=0
    for x in raw:
        carry,d=divmod(x+carry,10);ds.append(d)
    if carry:ds.append(carry)
    m=len(ds)//2
    return tuple(ds[i]+ds[-1-i] for i in range(m)),2*ds[m] if len(ds)%2 else None,carry
def ports(q,c):
    l=[0]
    for x in q:l.append((x+l[-1])//10)
    h=[0]*(len(q)+1);h[-1]=l[-1] if c is None else (c+l[-1])//10
    for i in range(len(q)-1,-1,-1):h[i]=(q[i]+h[i+1])//10
    return l,h
def large_runs(q):
    pos=0;out=[]
    for a,grp in groupby(q):
        k=len(list(grp))
        if k>=80:out.append((pos,pos+k,a))
        pos+=k
    assert len(out)==4
    return out
def compress(q,runs,slacks):
    out=[];prev=0;cuts=[]
    for (lo,hi,a),s in zip(runs,slacks):
        out.extend(q[prev:lo]);start=len(out)
        assert hi-lo>=s
        out.extend([a]*(hi-lo-s));cuts.append((start,len(out),a));prev=hi
    out.extend(q[prev:]);return tuple(out),cuts
def tile_step(v,g):
    assert v and v==v[::-1] and v[0]!=9
    sig=int(v[0]>9);a=1-sig
    q=(9,)+v+(9,)
    lo=[];l=a
    for z in q:l,d=divmod(z+l,10);lo.append(d)
    hi=[];h=a
    for z in q[::-1]:h,d=divmod(z+h,10);hi.append(d)
    hi=hi[::-1];assert h==sig and l==sig
    out=tuple(x+y for x,y in zip(lo,hi if not g else [9*(1-sig)]+hi[:-1]))
    j=0;k=len(out)
    while j<k and out[j]==9:j+=1
    while j<k and out[k-1]==9:k-=1
    v2=out[j:k];assert v2==v2[::-1]
    if g:assert len(v2)==len(v)+1 and j==1
    else:assert len(v2)<=len(v) and (len(v)-len(v2))%2==0
    return v2
def main():
    q=A+(9,)*100+X+(9,)*100+Y+(9,)*100+B+(18,)*200;c=18
    rows=[];v=X
    for t in range(123):
        rr=large_runs(q);base,cuts=compress(q,rr,(99,99,99,185))
        assert q[rr[0][1]:rr[1][0]]==(v if t<122 else (9,)+v[1:])
        assert q[rr[1][1]:rr[2][0]]==(C(v) if t<122 else C(v)[:-1]+(9,))
        assert any(x%2 for x in base[:cuts[0][0]])
        assert len(v)<=106
        rows.append((base,c,cuts))
        if t==122:break
        nxt,c2,g=step(q,c);assert g==int(t%4==3)
        if g:assert len(v)<106
        v=tile_step(v,g);q,c=nxt,c2
    assert rows[0][0]==A+(9,)+X+(9,)+Y+(9,)+B+(18,)*15
    count=0;zeros=[]
    for t in range(122):
        q,c,rr=rows[t];q2,c2,rr2=rows[t+1]
        y,z,g=step(q,c);assert (y,z,g)==(q2,c2,int(t%4==3))
        l,h=ports(q,c);assert h[0]==g
        for j,((a,b,s),(a2,b2,s2)) in enumerate(zip(rr,rr2)):
            if a==b:zeros.append((t,j,g))
            ok=False
            for i in range(a,b+1):
                if (s+l[i])//10!=l[i] or (s+h[i])//10!=h[i]:continue
                L=(s+l[i])%10;H=(s+h[i])%10
                if L+H!=s2:continue
                if not g:dest=i
                elif (1 if i==0 else (q[i-1]+h[i])%10)==H:dest=i
                elif i<len(q) and (q[i]+l[i])%10==L:dest=i+1
                else:continue
                if not a2<=dest<=b2:continue
                assert step(q[:i]+(s,)+q[i:],c)==(q2[:dest]+(s2,)+q2[dest:],c2,g)
                ok=True;count+=1;break
            assert ok,(t,j,rr[j],rr2[j])
    q,c,rr=rows[-1];assert c==18
    assert [(b-a,s) for a,b,s in rr]==[(29,18),(27,9),(29,0),(0,18)]
    assert len(v)==79
    print('PASS:',count,'all-parameter stock insertion gates; zero-width source gates:',zeros)
    print('Endpoint:',[(b-a,s) for a,b,s in rr],'true center coefficient',c,'tile width',len(v))
    for a in range(19):
        if a==9:continue
        sig=int(a>9);b=18-a
        assert (a+1-sig)%10+(b+sig)%10==9
    print('PASS: 18 exact complementary G seam cases')
if __name__=='__main__':main()
