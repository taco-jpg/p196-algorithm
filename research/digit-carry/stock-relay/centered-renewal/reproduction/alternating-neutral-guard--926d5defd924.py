"""Neutral guard [9,9] changes the alternating contact phase.

All calculations use exact original decimal carry. The repeated-state induction
in alternating-polarity-contact.md lifts this certificate to arbitrary stock
lengths and island count. Not a Lean-checked certificate.
"""
from pathlib import Path
from runpy import run_path
m=run_path(str(Path(__file__).with_name("alternating-polarity-contact.py")))
A,B,D,E,physical,parsed=(m[x] for x in ("A","B","D","E","physical","parsed"))

def guarded(n,N=200):
    q=A.copy();ss=[]
    for i in range(n):
        ss.append((len(q),len(q)+N))
        q += [9]*N
        q += B if i%2==0 else E
        if i<n-1:q += [9,9]+(D if i%2==0 else A)
    c=18 if n%2 else 0
    ss.append((len(q),len(q)+N))
    q += [c]*N
    return q,c,ss

def check(n):
    N=200
    q,c,ss=guarded(n,N)
    rows=[];ports=[]
    for t in range(120):
        assert any(x%2 for x in q)
        rows.append((q,c))
        q,c,g,p=physical(q,c)
        ports.append(p)
        assert g==int(t%4==3)
    rows.append((q,c))
    assert any(x%2 for x in q)
    assert c==(18 if n%2 else 0)
    marks=[]
    for a,b in ss:
        good=[j for j in range(a,b) if all(p[j]==p[j+1] for p in ports)]
        assert good
        marks.append(good[len(good)//2])
    # The first collective release is precisely the 119th clock.
    assert all(all(rows[t][0][j]==9 for j in marks[:-1]) for t in range(119))
    assert rows[119][0][marks[0]]==18
    w,s=parsed(q)
    assert s==[(18,N+27)]+[(9,N+26)]*(n-2)+[(18 if n%2==0 else 0,N+27)]+[(18 if n%2 else 0,N-15)]
    assert [len(x) for x in w]==[53]+[80]*(n-1)+[53,0]
    assert sum(w[0])%9==sum(w[-2])%9==0
    if n==2: assert all(sum(x)%9==0 for x in w)
    i=0
    for j,(x,L),wall in zip(marks,s,w):
        i+=len(wall)
        assert i<=j<i+L and q[j]==x
        i+=L
    if n>=5:
        cand=[(ss[1][0]+i,ss[3][0]+i) for i in range(1,N-1)
              if all(p[ss[1][0]+i]==p[ss[3][0]+i] for p in ports)]
        assert cand
        a,b=cand[len(cand)//2]
        assert sum(a<=j<b for j in marks)==2
        q2,c2,_=guarded(n+2,N)
        for t,(qq,cc) in enumerate(rows):
            assert (q2,c2)==(qq[:b]+qq[a:b]+qq[b:],cc)
            if t<120:q2,c2,_,_=physical(q2,c2)
    print("neutral guard PASS",n)

if __name__=="__main__":
    for n in range(2,7):check(n)
