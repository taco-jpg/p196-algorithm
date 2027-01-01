from inverse import *

def supports(t,d):
    # k>=3: fixed prefix, first free tile (normalization mismatch),
    # k-3 identical complete tiles, final tile, true-centre acceptance.
    j=(t+1)%8; g=G[t]; pre=B[t]+W[t]; target=template(j,3,d); N=len(target)-g; H=N//2
    assert len(d)<=1 and H in (b+3*m,b+3*m-1)
    def walk(S,ys,qs=None,first=False):
        for i,y in enumerate(ys):
            T=set()
            for a,b,h,f in S:
                for aa,bb,hh,q in arcs(g,a,b,h,y,qs[i] if qs is not None else -1):
                    T.add((aa,bb,hh,f or (first and q!=W[t][i])))
            S=frozenset(T)
        return S
    S=walk(frozenset({(0,g,g,False)}),target[:len(pre)],pre)
    S=walk(S,W[j],first=True)
    tail=target[len(pre)+m:H]
    def good(S):
        for a,b,h,f in walk(S,tail):
            if not f:continue
            if N%2==0:
                if a==b and (not g or target[H]==2*h):return True
            else:
                for q in range(0,19,2):
                    bb,v=divmod(q+a,10)
                    if bb==b and target[H]==(v+h if g else 2*v):return True
        return False
    seen={}; accept=[]
    while S not in seen:
        seen[S]=len(accept); accept.append(good(S)); S=walk(S,W[j])
    mu=seen[S]; period=len(accept)-mu
    for k in range(3,10):
        i=k-3; a=accept[i if i<len(accept) else mu+(i-mu)%period]
        assert a==(count_reduced(t,d,k)>0)
    return mu,period,accept

roots=[(j,d) for j in range(8) for d in [b'']+[bytes([v]) for v in range(0,19,2)]]
hist=Counter(); dead=[]; infinite=[]; finite=[]
for j,d in roots:
    t=(j-1)%8; mu,period,A=supports(t,d); low=[k for k in (0,1,2) if count_reduced(t,d,k)]
    hist[mu,period,tuple(A)]+=1
    if any(A[mu:]):infinite.append((j,list(d)))
    elif low or any(A):finite.append((j,list(d),low,[i+3 for i,a in enumerate(A[:mu]) if a]))
    else:dead.append((j,list(d)))
print('roots',len(roots),'all-width dead',len(dead),'finite-support',len(finite),'infinite-support',len(infinite))
print('subset orbits',dict(hist)); print('infinite-support roots',infinite);print('finite-support roots',finite);print('dead roots',dead)
print('support/count checks',len(roots)*7)
