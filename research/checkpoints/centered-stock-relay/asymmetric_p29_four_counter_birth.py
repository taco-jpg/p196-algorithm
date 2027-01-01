"""Exact four-counter, nine-clock P29 ancestry and centered-18 birth.
Independent stock loops; no unbounded-time recurrence claimed.
Run with Python 3. Center is actual digit; all arithmetic is original reverse-add.
"""
A=(10,4,1,7,5,5,9,13,4,4,5,7,1,8,2,2,7,8,4,1,6,6,2,3,1,8,6,7,4,9,9,15,4,9,17,1,9,6,7,3,3,8,5,1,2,7,7,1,8,2,4,5,5,5,9,13,4,2,8,5,8,9,9,9,9,9,8,5,8,2,4,13,9,5,5,5,4,2,8,1,7,7,2,1,5,8,3,3,7,6,8,1,4,15,9,9,2,1,2,9,6,8,0,0,7,5,15,9,0,4,0,5,0,9,12,0,3,9,0,9,14,7,0,0)
L=(7,5,15,9,0,4,0,5,0,9,12,0,3,9,0,9,14,7,0,0)
B=(7,14,9,1,4,1,3,0,8,0,2,8,9,11,3,5,0,8,6,8,4,5,9,15,9,1,3,9,3,9,8,9,3,4,1,6,15,9,2,5,0,8,8,2,3,2,0,7,17,9,5,2,0,5,8,1,9,6,3,5,0,9,0,0,1,5,5,5,14,9,7,0,1,9,11,0,3,7,9,18,6,1,1,4,1,9,6,4,1,14,9,7,5,2,3,5,0,7,6,1,4,4,10,9,5,9,3,6,8,13,9,5,0,0,3,2,3,7,8,2,3,2,0,8,9,9,5,5,0,6,0,0,9,13,10,9,0,3,3,0)
P=(10,2,5,11,3,11,5,13,8,12,0,2,13,9,5,2,0,7,4,8,3,2,11,4,9,9,9,14,9)
Q=(9,4,9,9,9,14,7,16,15,10,14,11,18,16,13,9,5,16,18,6,10,5,13,7,15,7,13,16,8)
C=(8,16,13,7,15,7,13,5,10,6,18,16,5,9,13,16,18,11,14,10,15,16,7,14,9,9,9,4,9)
P4=(18,14,0,2,10,10,6,0,7,8,18,9,1,5,9,6,4,3,12,10,10,12,13,10,13)
Q4=(5,8,5,6,8,8,6,15,14,12,9,13,17,9,0,10,11,18,12,8,8,16,18,4,0)
C4=(0,4,18,16,8,8,12,18,11,10,0,9,17,13,9,12,14,15,6,8,8,6,5,8,6)

def realize(q):
    h=[min(9,x) for x in q];l=[x-y for x,y in zip(q,h)]
    return int(''.join(map(str,h+l[::-1])))

def folded(n):
    s=tuple(map(int,str(n)));m=len(s)//2
    return tuple(s[i]+s[-1-i] for i in range(m)),s[m] if len(s)%2 else None

def physical(n):
    q,c=folded(n);raw=q+(() if c is None else (2*c,))+q[::-1]
    cs=[0];ds=[]
    for x in raw:
        a,d=divmod(x+cs[-1],10);cs.append(a);ds.append(d)
    g=cs[-1];width=len(raw)
    if g:ds.append(g)
    out=int(''.join(map(str,ds[::-1])))
    assert out==n+int(str(n)[::-1])
    def st(i):return (g,cs[i],cs[width-i],ds[width-i] if g else -1)
    return out,st

def root(u,v,w,k):
    return A[:30]+(9,)*u+A[30:63]+(9,)*v+A[63:95]+(9,)*w+A[95:]+L*k+B

def target(u,v,w,k):
    return P4+(9,)*(13+u)+Q4+(18,)*(3+v)+C4+(0,)*(8+w)+(18,)*(166+20*k),None

def main():
    a=len(A);b=a+len(L)
    assert (a,b,len(B))==(124,144,140)
    n=realize(A+L+B);vals=[n];states=[];tiles=[];witnesses=[]
    for t in range(10):
        q,c=folded(n);tiles.append(q[a:b]);assert len(tiles[-1])==20
        s=str(n);i=next(i for i in range(30) if s[i]!=s[-1-i]);witnesses.append((i,s[i],s[-1-i]))
        if t<9:
            n,st=physical(n);assert st(a)==st(b);states.append(st);vals.append(n)
    assert [st(a)[0] for st in states]==[1,0,0,0,1,0,0,0,0]
    assert folded(vals[4])[0][:99]==P+(9,)*4+Q+(18,)*4+C+(9,)*4
    assert folded(vals[4])[1]==1
    assert folded(vals[7])[0][-186:]==(4,)+(9,)*184+(14,)
    assert folded(vals[9])==target(0,0,0,1)
    for t,st in enumerate(states):print(t,st(a),tiles[t],'->',tiles[t+1])
    print('fixed nonpalindrome witnesses',witnesses)
    for i in (30,63,95):
        assert A[i]==9 and all(st(i)==st(i+1) for st in states)
    # Direct regressions of simultaneous independent stock insertion.
    # For arbitrary nonnegative counters, induction on the repeat loops proves the same result.
    for u,v,w,k in ((0,0,0,0),(1,2,3,1),(7,0,19,2),(0,8,200,0),(8,11,31,3)):
        z=realize(root(u,v,w,k))
        for t in range(10):
            s=str(z);i,x,y=witnesses[t];assert (s[i],s[-1-i])==(x,y)
            if t==4:
                prefix=P+(9,)*(4+u)+Q+(18,)*(4+v)+C+(9,)*(4+w)
                assert folded(z)[0][:len(prefix)]==prefix and folded(z)[1]==1
            if t<9:z+=int(s[::-1])
        assert folded(z)==target(u,v,w,k)
    print('independent four-counter regressions pass')
    for k in range(5):
        z=realize(root(0,0,0,k))
        for t in range(10):
            q,c=folded(z);base,bc=folded(vals[t]);assert q==base[:a]+tiles[t]*k+base[b:] and c==bc
            s=str(z);i,x,y=witnesses[t];assert (s[i],s[-1-i])==(x,y)
            if t<9:z+=int(s[::-1])
        assert folded(z)==target(0,0,0,k)
    print('five direct regressions pass; arbitrary counters follow by identical local carry ports')

if __name__=='__main__':main()
