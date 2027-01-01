"""Head-only arithmetic audit. No finite cap/orbit claim or Lean receipt."""
A=(1,0,0,0,0);B=(1,0)
def edge(p,r,b):
    c=(r+b)//10;g=(p+c)//10
    if g:return g,(p%10+1,(r+p//10)%10+(p+c)%10)
    return g,(2*p+c,(r+p//10)%10+(r+b)%10)
def advance(S,clock):
    for g in clock:
        S={v for p,r in S for b in (0,1) for gg,v in [edge(p,r,b)] if gg==g}
    return S

def audit():
    # Finite head relation, not a cap search. Once relation repeats, its
    # future is identical under deterministic set transition by B.
    out={}
    max_k=0
    for r in range(19):
        S=advance({(10,r)},A);seen=set();k=0
        while frozenset(S) not in seen:
            seen.add(frozenset(S));k+=1
            S=advance(S,B)
            R={t for p,t in S if p==10}
            if R:out[r,k]=R
        max_k=max(max_k,k)
    assert out=={(9,2):{16,17,18}}
    print('AB_HEAD2_PASS',out,'maximum set recurrence detection after',max_k,'B blocks')
if __name__=='__main__':audit()
