"""DBB four-head balanced returns; exact uniform insertion, not all-time."""
from dbb_audit import G, K, R, C, E, row, integer, fold, folded_step
Ledge=[(13,9,11,15,2,6,4),(4,4,2,8,8,8,10,14),
       (8,8,4,16,16,17,1),(16,16,9,13,14,15,4),
       (7,14,7,4,9,11,10,14),(15,8,15,9,9,3,2),
       (6,14,14,5,9,13,5,12),(13,9,9,12,9,6,12,4)]
Lself=[(13,9,9,9,16,2,6,4),(4,4,0,0,7,9,8,10,14),
       (8,8,0,0,14,18,17,1),(16,16,0,1,9,18,15,4),
       (7,14,7,1,11,8,15,10,14),(15,8,15,3,2,18,11,2),
       (6,14,14,9,5,11,11,4,12),(13,9,9,9,12,3,3,10,4)]

def audit(L,expected):
    # First macro, original width-uniform table and independent integer replay.
    for t,g in enumerate(G):
        q,c=row(L,3,t);q1,c1,gg,l,h,B=folded_step(q,c)
        assert (q1,c1)==row(L,3,t+1) and gg==g
        cut=len(L[0])+2
        assert q[cut-1:cut+1]==(9,9) and (l[cut],h[cut])==(E[t],1-E[t])
        if g:assert B[cut-1]==9*E[t]
    for M in range(3,101):
        n=integer(*row(L,M,0))
        for t in range(8):
            assert fold(n)==row(L,M,t) and str(n)!=str(n)[::-1]
            if t<7:n+=int(str(n)[::-1])
    # Second macro: use a deeper fixed insertion cut with M=8. Each source
    # row retains both adjacent nines and all complete Opp9 ports, so every
    # M>=8 has the same head and terminal after fourteen ordinary steps.
    M=8;cut=len(L[0])+5;q,c=row(L,M,0);n=integer(q,c);ports=[]
    for t,g in enumerate(G+G):
        assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
        q1,c1,gg,l,h,B=folded_step(q,c)
        assert gg==g and q[cut-1:cut+1]==(9,9) and l[cut]+h[cut]==1
        if g:assert B[cut-1]==9*l[cut]
        ports.append(l[cut]);q,c=q1,c1;n+=int(str(n)[::-1])
    assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
    assert q[:4]==expected and c is None
    # Output gap has lost exactly two cells from the original M+1.
    x=max(i for i in range(cut) if q[i]!=9)
    y=min(i for i in range(cut,len(q)) if q[i]!=9)
    assert y-x-1==M-1
    print('HEAD4',L[0][:4],L[-1][:4],q[:4],'ports',ports,'gap loss 2')

if __name__=='__main__':
    audit(Ledge,(13,9,10,5))
    audit(Lself,(13,9,9,14))
    print('HEAD4_RETURN_PASS: 196 seeds, 1372 direct first-macro transitions, 28 second-horizon full-port checks')
