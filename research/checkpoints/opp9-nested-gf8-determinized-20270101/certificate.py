"""Exact finite carry-state closure for nested GFGFGFGF returns. Not Lean."""
from collections import defaultdict

CAL=(1,0)*4
ROOT=tuple((0,g,g) for g in CAL)
CENTERS=(None,*range(0,19,2))

def edges(S,q):
    def rec(t,x,P):
        if t==len(CAL):
            if x==q: yield P
            return
        l,h,d=S[t];g=CAL[t];L,a=divmod(x+l,10)
        for H in (0,1):
            hh,b=divmod(x+H,10)
            if hh==h:
                yield from rec(t+1,a+(d if g else b),P+((L,H,b if g else 0),))
    return set(rec(0,q,()))

def tail(S,c):
    q=()
    for (l,h,d),g in zip(S,CAL):
        A=[]
        for x in q: l,a=divmod(x+l,10);A.append(a)
        if c is None: H=l;v=None
        else: H,v=divmod(c+l,10)
        B=[]
        for x in q[::-1]: H,b=divmod(x+H,10);B.append(b)
        if H!=h: return None
        B=B[::-1]
        if g:
            q=tuple(a+b for a,b in zip(A,[d]+B));last=B[-1] if B else d
            if c is None: c=2*last
            else: q+=(v+last,);c=None
        else:
            q=tuple(a+b for a,b in zip(A,B));c=None if v is None else 2*v
    assert len(q)==2
    return q,c

def main():
    Q=[ROOT];ids={ROOT:0};N=[]
    for i,S in enumerate(Q):
        r={}
        for q in range(1 if i==0 else 0,19):
            T=set()
            for P in edges(S,q):
                if P not in ids: ids[P]=len(Q);Q.append(P)
                T.add(ids[P])
            if T:r[q]=T
        N.append(r)
    assert not any(0 in T for r in N for T in r.values())
    print('PORTS',len(Q),sum(len(set().union(*r.values())) for r in N))
    assert len(Q)==244785
    D=[frozenset([0])];di={D[0]:0};M=[]
    for S in D:
        r=defaultdict(set)
        for s in S:
            for a,T in N[s].items():r[a].update(T)
        out={}
        for a,T in r.items():
            T=frozenset(T)
            if T not in di:di[T]=len(D);D.append(T)
            out[a]=di[T]
        M.append(out)
    print('SUBSETS',len(D),sum(map(len,M)),max(map(len,D)))
    assert (len(D),sum(map(len,M)),max(map(len,D)))==(20886,22276,32)
    tails=[{c:z for c in CENTERS if (z:=tail(s,c)) is not None} for s in Q]
    V={}
    for i,S in enumerate(D):
        if i==0:continue
        for s in S:
            for c,z in tails[s].items():
                assert (i,c) not in V
                V[i,c]=z
    E={}
    for (i,c),((a,b),cc) in V.items():
        t=M[i].get(a)
        if t is None:continue
        u=M[t].get(b)
        if u is not None and (u,cc) in V:E[i,c]=(u,cc)
    print('PHYSICAL CLASSES',len(V),'NEXT RETURN EDGES',len(E))
    assert (len(V),len(E))==(10980,35)
    assert not (set(E)&set(E.values()))
    # Sharp witness, compare original decimal steps and actual center.
    n=84799;rows=[]
    for t in range(17):
        s=str(n);m=len(s)//2
        q=tuple(int(s[i])+int(s[-1-i]) for i in range(m))
        c=2*int(s[m]) if len(s)%2 else None
        assert s!=s[::-1]
        if t%8==0:rows.append((q,c,n))
        if t<16:
            v=n+int(s[::-1]);assert len(str(v))-len(s)==CAL[t%8];n=v
    assert rows==[((17,13),14,84799),((17,13,14,5),18,977293768),((17,13,14,5,11,6),8,9772534363768)]
    print('SHARP',rows)

if __name__=='__main__':main()
