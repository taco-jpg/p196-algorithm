"""Exact cyclic stock and independently normalized true-center controls.
No finite cap search; no all-time existence claim.
"""
A='00001110001'
B='1000'*6
CAL=A+B+'11'
HEAD=(1,2,4,9,18,9,10,1,2,4,9,10,1,2,5,10,1,2,5,10,1,2,5,10,1,2,5,10,1,2,5,10,1,2,4,9,10,1)
INIT=(2,16,16,2)

def cyclic(U,g):
    assert len(U)==4 and any(x!=9 for x in U)
    def normal(W):
        ends=[]
        for start in (0,1):
            c=start
            for x in W: c=(x+c)//10
            ends.append(c)
        assert ends[0]==ends[1]
        c=ends[0]; port=c; digits=[]
        for x in W:
            digits.append((x+c)%10); c=(x+c)//10
        assert c==port
        return port,tuple(digits)
    l,u=normal(U); h,v=normal(U[::-1]); v=v[::-1]
    w=tuple(v[(i-g)%4] for i in range(4))
    out=tuple(x+y for x,y in zip(u,w))
    witness=next((i for i in range(4) if u[i]!=w[i]),None)
    return out,l,h,v[-1] if g else -1,u,w,witness

def normalize(q):
    c=0; d=[]
    for x in q:
        d.append((x+c)%10); c=(x+c)//10
    if c:d.append(c)
    return tuple(d),c

def value(q):return sum(x*10**i for i,x in enumerate(q))
def rev(n):return int(str(n)[::-1])

def checks():
    U=INIT; R=0; rows=[]; checked=0
    for t,g in enumerate(map(int,CAL)):
        V,l,h,delay,u,v,w=cyclic(U,g)
        assert V!=(9,)*4 and all(V[i]+V[(i+2)%4]==18 for i in range(4))
        assert w is not None,(t,U,g,u,v)
        assert any((HEAD[t]+r)//10==g and (HEAD[t]%10+1 if g else 2*HEAD[t]+r)==HEAD[t+1] for r in (0,1))
        for k in (4,5,6,17):
            L=4*k+R
            C=tuple(U[i%4] for i in range(L))
            assert C==C[::-1]
            assert L%2==0 or C[L//2]%2==0
            p=10 if g else 1
            q=(p,)+C+(p,)
            d,g0=normalize(q); assert g0==g
            n=value(q); assert n==value(d)
            assert n!=rev(n)
            Q=tuple(x+y for x,y in zip(d,d[::-1]))
            assert value(Q)==n+rev(n)
            R1=L+g
            for i in range(1+8,1+R1-8):
                assert Q[i]==V[(i-1)%4],(t,i,Q[i],V)
            C1=tuple(V[i%4] for i in range(R1))
            assert C1==C1[::-1]
            assert R1%2==0 or C1[R1//2]%2==0
            checked+=1
        rows.append((t,g,HEAD[t],U,l,h,delay,u,v,w,V))
        R+=g;U=V
    assert U==INIT and R==12 and HEAD[-1]==HEAD[0]
    for t,g,head,U,l,h,d,u,v,w,V in rows:
        print(f'{t:02d} {"G" if g else "F"} head={head:2d} U={U} cut=({l},{h},{d}) mismatch={w}: {u[w]}!={v[w]} next={V}')
    print(f'PASS: {len(rows)} cyclic exact transitions, {checked} true-center ordinary integer controls; G={R}; 37-clock tile and scalar head return.')
if __name__=='__main__':checks()
