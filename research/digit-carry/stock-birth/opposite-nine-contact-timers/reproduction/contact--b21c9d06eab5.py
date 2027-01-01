"""Exact high-stock contact parametrization. Paper proof in README; no Lean claim."""
from itertools import groupby
P2=(17,1,3,3,8,4,9,0,8,6,2,7,9,14,9)
O22=(17,1,3,3,8,4,9,0,8,11,7,9,14,9,7,18,11,6)
R=(4,9,11)
W=(1,0,1,0,1,0,1,0,0)
E=(1,0,1,0,1,0,0,1,0)
def step(q,c):
    l=[0]; A=[]
    for x in q:b,a=divmod(x+l[-1],10);l.append(b);A.append(a)
    if c is None:h=[l[-1]];C=None
    else:b,C=divmod(c+l[-1],10);h=[b]
    B=[]
    for x in reversed(q):b,v=divmod(x+h[-1],10);h.append(b);B.append(v)
    h.reverse();B.reverse();g=h[0]
    if not g:return tuple(a+b for a,b in zip(A,B)),None if C is None else 2*C,g,l,h,B
    t=tuple(a+b for a,b in zip(A,[1]+B[:-1]))
    return (t,2*B[-1],g,l,h,B) if C is None else (t+(C+B[-1],),None,g,l,h,B)
def integer(q,c=None):
    a=[max(0,x-9) for x in q];b=[x-y for x,y in zip(q,a)]
    if not a[0]:a[0]=q[0];b[0]=0
    return int(''.join(map(str,a+([] if c is None else [c//2])+b[::-1])))
def fold(n):
    a=list(map(int,str(n)));k=len(a)//2
    return tuple(a[i]+a[-1-i] for i in range(k)),2*a[k] if len(a)%2 else None

def birth(M, verify=False, integer_out=False):
    q=P2+(9,)*M+R;c=None;n=integer(q)
    for t in range(19):
        z,d,g,l,h,B=step(q,c)
        if t<18:
            assert g==W[t%9] and (l[21],h[21])==(E[t%9],1-E[t%9])
            assert q[20:22]==(9,9)
            if g: assert B[20]==9*E[t%9]
        else:
            assert (q,c)==(O22+(9,)*(M+1)+R,None)
            assert g==1 and (l[21],h[21])==(0,0)
            assert q[20:22]==(9,9) and B[20]==9
        if verify:
            assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
            n+=int(str(n)[::-1])
        q,c=z,d
    if verify: assert fold(n)==(q,c) and str(n)!=str(n)[::-1]
    L=q[:19];rr=q[19+M:];assert q[19:19+M]==(18,)*M and L[-1]!=18 and rr[0]!=18
    return (L,rr,c,n) if integer_out else (L,rr,c)

def stream(L,R,c):
    q=L+(18,)*3+R;a=len(L);b=a+3
    z,d,g,l,h,B=step(q,c)
    x=int(g or l[a]==0); y=int(not g and h[b]==0)
    assert z[a+x:b-y]==(18,)*(3-x-y)
    assert a+x>0 and z[a+x-1]!=18 and b-y<len(z) and z[b-y]!=18
    return z[:a+x],z[b-y:],d,x,y,g

def make_contacts(T):
    L,R,c=birth(12,True); assert (L,R,c)==birth(13,True)
    print('BIRTH',L,R,c)
    D=0;G=0; contacts=[];history=[(L,R,c,D)]
    for t in range(1,T+1):
        L,R,c,x,y,g=stream(L,R,c);G+=g;D+=x+y
        assert len(L)==len(history[-1][0])+x
        assert len(R)>=len(history[-1][1])+y
        assert D>=G>=t//5
        history.append((L,R,c,D))
        if x+y and D+1>=12:contacts.append((t,D+1))
    return history,contacts

def audit(T=180):
    H,contacts=make_contacts(T);total=0;maxgap=0;maxgap_post=0
    for t,M in contacts:
        L,R,c,n=birth(M,True,True);q=L+(18,)*M+R
        for s in range(t+1):
            L,R,d,D=H[s];assert (q,c)==(L+(18,)*(M-D)+R,d) and fold(n)==(q,c)
            assert str(n)!=str(n)[::-1]
            if s<t: assert M-D>=2
            else:assert M-D==1
            if s==t:break
            q,c,g,*_=step(q,c);n+=int(str(n)[::-1]);total+=1
        # One more true step is safe, but not a renewal proof.
        z,d,g,l,h,B=step(q,c);n+=int(str(n)[::-1]);assert fold(n)==(z,d) and str(n)!=str(n)[::-1]
        def oppgap(q,c):
            _,_,_,l,h,_=step(q,c);a=0;best=0
            for x,rr in groupby(q):
                k=len(tuple(rr));b=a+k
                if x==9 and l[a]!=h[a]:best=max(best,k)
                a=b
            return best
        maxgap=max(maxgap,oppgap(q,c));maxgap_post=max(maxgap_post,oppgap(z,d))
    print('CONTACT_PASS',len(contacts),total,'post-contact checks',len(contacts),'max Opp9 at/after contact',maxgap,maxgap_post,'last',contacts[-1])
if __name__=='__main__':audit()
