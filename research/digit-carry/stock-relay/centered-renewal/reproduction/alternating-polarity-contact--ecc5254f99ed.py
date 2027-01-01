"""Exact finite carry certificate: alternating P53 opposite-polarity contact.

No Lean verification claimed. Original decimal addition, no bounded search assumption.
For proof and scope see alternating-polarity-contact.md.
"""
from itertools import groupby

A = [1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2]
B = [18-x for x in A[::-1]]
D = [18-x for x in A]
E = [18-x for x in B]

def physical(q,c):
    # q is outside-in pair sum; c is twice actual center digit or None.
    m=len(q)
    s=q+([] if c is None else [c])+q[::-1]
    n=len(s)
    carry=[0]*(n+1)
    dig=[0]*n
    for j in range(n-1,-1,-1):
        carry[j],dig[j]=divmod(s[j]+carry[j+1],10)
    g=carry[0]
    states=[(carry[n-i],carry[i],(g if i==0 else dig[i-1]) if g else -1)
            for i in range(m+1)]
    out=([g]+dig) if g else dig
    h=len(out)//2
    qnew=[out[i]+out[-i-1] for i in range(h)]
    cnew=2*out[h] if len(out)%2 else None
    # Exact physical local transducer, including growth delay.
    for i in range(m):
        l,h,p=states[i]
        ll,hh,pp=states[i+1]
        assert (q[i]+l)//10==ll and (q[i]+hh)//10==h
        a=(q[i]+l)%10
        b=(q[i]+hh)%10
        assert qnew[i]==a+(p if g else b) and pp==(b if g else -1)
    return qnew,cnew,g,states

def build(n,us,vs,z):
    q=A.copy()
    stocks=[]; gaps=[]
    for i in range(n):
        stocks.append((len(q),len(q)+us[i]))
        q += [9]*us[i]
        q += B if i%2==0 else E
        if i<n-1:
            gaps.append((len(q),len(q)+vs[i]))
            q += [18 if i%2==0 else 0]*vs[i]
            q += D if i%2==0 else A
    end=18 if n%2 else 0
    stocks.append((len(q),len(q)+z))
    q += [end]*z
    return q,end,stocks,gaps

def parsed(q,lim=100):
    w=[]; s=[]; p=0; e=0
    for x,g in groupby(q):
        l=len(list(g))
        if l>=lim:
            w.append(q[e:p]); s.append((x,l)); e=p+l
        p+=l
    w.append(q[e:])
    return w,s

def certificate(n,v,T,N=200):
    q,c,ss,gg=build(n,[N]*n,[v]*(n-1),N)
    rows=[]; ports=[]
    for t in range(T):
        assert any(x%2 for x in q)  # rules out a palindrome
        rows.append((q,c))
        q,c,g,p=physical(q,c)
        ports.append(p)
        assert g==int(t%4==3)
    rows.append((q,c))
    assert any(x%2 for x in q)
    assert c==(18 if n%2 else 0)
    def mark(a,b):
        good=[j for j in range(a,b) if all(p[j]==p[j+1] for p in ports)]
        return good[len(good)//2] if good else None
    marks=[mark(a,b) for a,b in ss]
    gaps=[mark(a,b) for a,b in gg]
    assert all(j is not None for j in marks)
    if v==12: assert all(j is not None for j in gaps)
    if T==24:
        assert rows[-1]==build(n,[N+6]*n,[v-6]*(n-1),N-3)[:2]
        assert all(rows[-1][0][j]==rows[0][0][j] for j in marks+([x for x in gaps if x is not None]))
        # Verify marked columns really lie in the endpoint's intended stocks.
        _,_,ss2,gg2=build(n,[N+6]*n,[v-6]*(n-1),N-3)
        assert all(a<=j<b for j,(a,b) in zip(marks,ss2))
        if v==12: assert all(a<=j<b for j,(a,b) in zip(gaps,gg2))
    else:
        w,s=parsed(rows[-1][0])
        target=[(18,N+28)]+[(9,N+26)]*(n-2)+[(18 if n%2==0 else 0,N+28)]+[(18 if n%2 else 0,N-15)]
        assert s==target
        assert [len(x) for x in w]==[52]+[78]*(n-1)+[52,0]
        assert [sum(x)%9 for x in w]==([6,6,6,0] if n==2 else
            [6,7]+[1 if j%2==0 else 8 for j in range(n-3)]+[7 if n%2==0 else 2,6 if n%2==0 else 3,0])
        # Check marker lies inside the intended final run.
        i=0
        for j,(x,L),wall in zip(marks,s,w):
            i+=len(wall)
            assert i<=j<i+L and rows[-1][0][j]==x
            i+=L
    if n>=5:
        # Repeat a two-island tile between interior stocks of equal parity.
        candidates=[(ss[1][0]+i,ss[3][0]+i) for i in range(1,N-1)
                    if all(p[ss[1][0]+i]==p[ss[3][0]+i] for p in ports)]
        assert candidates
        a,b=candidates[len(candidates)//2]
        # Each repeated tile contains precisely two marked nine stocks.
        assert sum(a<=j<b for j in marks)==2
        assert sum(a<=j<b for j in gaps if j is not None)==(2 if v==12 else 0)
        q2,c2,*_=build(n+2,[N]*(n+2),[v]*(n+1),N)
        for t,(qq,cc) in enumerate(rows):
            assert (q2,c2)==(qq[:b]+qq[a:b]+qq[b:],cc)
            if t<T: q2,c2,_,_=physical(q2,c2)
    print("PASS",n,v,T)

if __name__=="__main__":
    for n in range(2,7):
        for v,T in ((12,24),(6,24),(0,122)):
            certificate(n,v,T)
    print("All finite carry and repeated-tile checks passed.")
