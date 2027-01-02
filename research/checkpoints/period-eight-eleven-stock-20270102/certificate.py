# Exact positive stock certificate and conditional finite head-return checker.
W=(1,2,9,14,11,10,11,14,9,2,1)
C=(21993513812480,8799336792576,30811055990018,162730985928962,96771040884995,110107949536259,88202560668163,96845129065475,162748147710209,8799331825921,30811062277376)
A=tuple(tuple(((a>>(6*t))&1,(a>>(6*t+1))&1,(a>>(6*t+2))&15) for t in range(8)) for a in C)
def column(a,b,q):
    row=[]
    for t,m in enumerate('FGFSFGFS'):
        L,H,D=a[t]; lo,h,E=b[t]
        l0,l=divmod(q+L,10); h0,v=divmod(q+h,10)
        assert (l0,h0)==(lo,H)
        row.append(q)
        if m=='G':
            assert v==E; q=l+D
        elif m=='S':
            assert l==D; q=E+v
        else:
            assert D==E==0; q=l+v
    assert q==row[0]
    return tuple(row)
cols=tuple(column(A[i],A[(i+1)%11],q) for i,q in enumerate(W))
assert any(c[:4]!=c[4:] for c in cols)
center=[]
for k in (0,4):
    a,b,c,d=A[0][k:k+4]
    assert a[0]==a[1] and a[2]==0 and b[0]==b[1]
    x=b[2]; h,y=divmod(2*x+c[0],10)
    assert (h,c[2])==(c[1],0)
    assert divmod(2*y+d[0],10)==(d[1],d[2])
    center.extend((None,None,x,y))
assert center==[None,None,2,4,None,None,0,0]
def target(j):
    j%=11; a=A[j]; b=A[(j-1)%11]
    out=[]
    for t in range(8):
        L,H,D=(a if t<4 else b)[t]
        if t==3: D=cols[(j-1)%11][4]-D
        if t==7: D=cols[(j-2)%11][0]-D
        assert 0<=D<=9
        out.append((L,H,D if t%2 else 0))
    return tuple(out)
def head_macro(head,j,require_safe=False):
    q=tuple(head)
    for t,(L,H,D) in enumerate(target(j)):
        lo=0; hi=H; l=[]; v=[]
        for x in q: lo,d=divmod(x+lo,10); l.append(d)
        for x in q[::-1]: hi,d=divmod(x+hi,10); v.append(d)
        v=v[::-1]
        if lo!=L or hi!=t%2 or (hi and v[-1]!=D): return None
        if require_safe and l[0]==(1 if hi else v[0]): return None
        q=tuple(a+b for a,b in zip(l,([1]+v[:-1]) if hi else v))
    return q
def head_return(head,j=0,m=1):
    # A positive result gives a growing finite-seed orbit, starting after one full return.
    if not head or not 1<=head[0]<=18 or any(not 0<=q<=18 for q in head) or m<1: return False
    q=tuple(head)
    for k in range(11*m):
        q=head_macro(q,j,True)
        if q is None: return False
        j=(j-2)%11
    return q==tuple(head)
def fold(n):
    d=tuple(map(int,str(n))); k=len(d)//2
    return tuple(d[i]+d[-1-i] for i in range(k)),d[k] if len(d)%2 else None
def num(q):
    a=[min(x,9) for x in q]; b=[x-y for x,y in zip(q,a)]
    assert a[0]>0
    return int(''.join(map(str,a+b[::-1])))
head=(8,13,5,2,9); j=3; out=head_macro(head,j,True)
assert out==(8,12,14,1,3)
for k in (0,1,2,7,20):
    stock=W[j:]+W*k; n=num(head+stock)
    for t in range(8):
        assert fold(n)[1]==center[t] and str(n)!=str(n)[::-1]
        z=n+int(str(n)[::-1]); assert len(str(z))-len(str(n))==t%2; n=z
    assert fold(n)==(out+(W[(j-2)%11],W[(j-1)%11])+stock,None)
    assert str(n)!=str(n)[::-1]
trace=sum((target((-2*k)%11) for k in range(11)),())
assert len(trace)==88 and all(trace!=trace[:p]*(88//p) for p in range(1,88) if 88%p==0)
charge=0
for L,H,D in trace: charge=(2*charge+H-L-D)%3
assert charge==0
assert not head_return(head,j)
print('PASS: period-8 stock, true center, five actual growing embeddings, primitive 88-clock forcing; no head return')
