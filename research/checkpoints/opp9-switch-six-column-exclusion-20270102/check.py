"""Exact finite frontier projection for ONE targeted calendar, not a cap census."""
from itertools import product
W='GFGFFGFGFFFGFGFFGFFGF'
P=(15,6,12,3,7,14,5,10,1,3,7,15)
Q=(15,6,12,3,7,14,5,10,1,3,7,14,5,11,2,5,11,2)
def heads(w):
    S={(h,) for h in range(1,19)}
    for c in w:
        S={p+((p[-1]%10+1) if c=='G' else 2*p[-1]+b,)
           for p in S for b in (0,1) if (p[-1]+b>=10)==(c=='G')}
    return S
def frontier(w,H,K):
    T=len(w); opts=[]
    for t,c in enumerate(w):
        opts.append(tuple(b for b in (0,1)
            if ((H[t]+b)//10)==(c=='G') and
            H[t]%10+(1 if c=='G' else (H[t]+b)%10)==H[t+1]))
    S={(tuple(q//10 for q in H[:-1]),r,tuple((q+b)%10 for q,b in zip(H,r)))
       for r in product(*opts)}
    counts=[len(S)]
    for k in range(1,K):
        N=set()
        for l,h,bprev in S:
            def rec(t,q,ls,rs,bs):
                if t==T:
                    N.add((ls,rs,bs));return
                lo,a=divmod(q+l[t],10)
                for r in (0,1):
                    ho,b=divmod(q+r,10)
                    if ho==h[t]:
                        rec(t+1,a+(bprev[t] if w[t]=='G' else b),
                            ls+(lo,),rs+(r,),bs+(b,))
            for q in range(19):rec(0,q,(),(),())
        S=N;counts.append(len(S))
    return counts
if __name__=='__main__':
    S=heads(W)
    assert len(S)==17
    assert sum(p[11]==15 for p in S)==13
    assert sum(p[11]==14 for p in S)==4
    assert all(p[:12]==P or p[:18]==Q for p in S)
    assert frontier(W[:11],P,6)==[16,48,120,132,72,0]
    assert frontier(W[:17],Q,2)==[128,0]
    print('PASS: all 17 scalar histories excluded by exact 6/2-column projections')
