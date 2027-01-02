"""Exact reverse-and-add predecessor-width decoder and rank-family obstruction."""
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)

def inverse(s,g):
    # Return full folded digit-sum word, or the first impossibility.
    d=list(map(int,s[::-1])); L=len(d)-g
    if L<1 or (g and d[-1]!=1):return None,('width',)
    a,b=0,g; qs=[]
    for i in range(L//2):
        j=L-1-i
        v0=d[j]-d[i]+10*b+a
        u,v=divmod(v0,10)
        q=d[i]+10*u-a
        if not (u in (0,1) and v in (0,1) and 0<=q<=18 and (i or q>0)):
            return None,(i,d[i],d[j],a,b,v0)
        qs.append(q);a,b=u,v
    if L%2:
        q=d[L//2]+10*b-a
        if not (0<=q<=18 and q%2==0 and (L>1 or q>0)):
            return None,('center',q)
        qs.append(q)
    elif a!=b:return None,('seam',a,b)
    return tuple(qs),None

def family(m,k,stretch=0):
    Q=10**m;A=Q+2;B=A+10**(m-1)+10;L=(k+1)*m; I=[]
    def ns(j):
        if not I:return 0
        H=I[-1][0]+I[-1][1]
        return H+(2+(j-H//m-2)%k+stretch*k)*m
    for j in range(k):
        p=ns(j);l=L+stretch*k*m
        I.extend([(p,l,Q),(p+l,l,Q+1)])
    for j in list(range(1,k))+[0]:I.append((ns(j),L+stretch*k*m,B if j==0 else A))
    return sum(b*(10**l-1)*10**p for p,l,b in I)

def step(n):return n+int(str(n)[::-1])
def folded(n):
    d=list(map(int,str(n)));return tuple(d[i]+d[-i-1] for i in range((len(d)+1)//2))

def test():
    # Exact complete width spectrum for all targets through 19999, by brute force.
    D={}
    for n in range(1,20000):
        s=step(n)
        if s<20000:D.setdefault(s,set()).add((len(str(n)),folded(n)))
    for t in range(1,20000):
        s=str(t);pred=set()
        for g in (0,1):
            q,err=inverse(s,g)
            if q is not None:pred.add((len(s)-g,q))
        assert pred==D.get(t,set()),(t,pred,D.get(t))
    cases=0
    for m in range(3,16):
        for k in range(2,11):
            for st in (0,1):
                n=family(m,k,st);s=str(n);t=str(step(n))
                assert len(s)==len(t) and s!=s[::-1] and t!=t[::-1]
                assert int(t)%(10**(m*k)-1)==0
                assert inverse(t,0)==(folded(n),None)
                q,e=inverse(t,1)
                assert q is None and e[0]==m-2 and e[-1]==2,(m,k,st,e)
                cases+=1
    print('PASS: 19999 complete predecessor spectra; 234 exact rank-family and stretched cases',cases)
if __name__=='__main__':test()
