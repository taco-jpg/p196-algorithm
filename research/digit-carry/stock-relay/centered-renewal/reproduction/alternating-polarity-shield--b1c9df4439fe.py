"""Extend alternating-polarity-contact.py to the phase-synchronized shielded release."""
from pathlib import Path
from runpy import run_path
m=run_path(str(Path(__file__).with_name("alternating-polarity-contact.py")))
A,B,D,E,physical,build,parsed=(m[x] for x in ("A","B","D","E","physical","build","parsed"))
C=[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,7,1]

def synchronized(n):
    N=200
    q,c,ss,_=build(n,[N]*n,[0]*(n-1),N)
    rows=[]; ports=[]
    for t in range(144):
        assert any(x%2 for x in q)
        rows.append((q,c))
        q,c,g,p=physical(q,c)
        assert g==int(t%4==3)
        ports.append(p)
    rows.append((q,c))
    assert any(x%2 for x in q)
    assert c==(18 if n%2 else 0)
    marks=[]
    for a,b in ss:
        good=[j for j in range(a,b) if all(p[j]==p[j+1] for p in ports)]
        assert good
        marks.append(good[len(good)//2])
    w,s=parsed(q)
    assert s==[(18,N+16)]+[(9,N+24)]*(n-2)+[(18 if n%2==0 else 0,N+16)]+[(18 if n%2 else 0,N-18)]
    if n==2:
        assert [len(x) for x in w]==[61,90,61,0]
        assert [sum(x)%9 for x in w]==[6,6,6,0]
    else:
        assert [len(x) for x in w]==[61,85]+[80]*(n-3)+[85,61,0]
        assert [sum(x)%9 for x in w]==[6,3]+[0]*(n-3)+[3 if n%2==0 else 6,6 if n%2==0 else 3,0]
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
        q2,c2,*_=build(n+2,[N]*(n+2),[0]*(n+1),N)
        for t,(qq,cc) in enumerate(rows):
            assert (q2,c2)==(qq[:b]+qq[a:b]+qq[b:],cc)
            if t<144:q2,c2,_,_=physical(q2,c2)
    print("synchronized PASS",n)

if __name__=="__main__":
    m["certificate"](1,6,24)
    for n in range(2,7):synchronized(n)
    assert sum(C)%9==0
    # Independent finite replay of a shielded chain. The general shield
    # argument in the note, not this sample, supplies arbitrary k.
    for n in (2,3,4,5,6):
        q,c,*_=build(n,[200]*n,[0]*(n-1),200)
        suffix=q[:]; c2=c
        prefix=A+[9]*200+B+[18]*500+C+[0]*500
        j=len(prefix);q=prefix+q
        for t in range(144):
            assert q[j:]==suffix and c==c2
            q,c,g,_=physical(q,c)
            suffix,c2,g2,_=physical(suffix,c2)
            assert g==g2==int(t%4==3)
        assert q[j:]==suffix and c==c2
        assert q[:52]==A and q[52:52+236]==[9]*236 and q[52+236:52+236+52]==B
    print("all phase synchronization and shielded examples passed")
