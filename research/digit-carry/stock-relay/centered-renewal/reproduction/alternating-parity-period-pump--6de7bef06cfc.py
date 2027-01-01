"""Exact periodic-cut quotient scout, not a proof from a finite trajectory.

Each periodic insertion/deletion checks equal low and high cut carries and
equal pending high residue. This is a loop of the original folded transducer.
A return of the complete quotient state (q,c,p) with nonnegative net deleted
period count would establish an indefinitely pumpable family, provided every
row has the odd witness and the insertion/deletion cuts retain a full period
on both sides (a finite initial reserve pays any negative prefix balance).
This run does NOT find such a return.

Command: python alternating_parity_period_pump.py 1 1 2 1 15 3500
Observed: no cycle, balance -12, minimum -12, final reduced width 4226.
This is a negative scout of one seed family, not an impossibility theorem.
"""
from alternating_parity_bootstrap import A,B,X,Y,step,ports
import sys

def ringstep(p,g):
    n=len(p)
    if all(x==9 for x in p):return p
    L=[0]*n;H=[0]*n
    l=int(next(x for x in p[::-1] if x!=9)>9)
    h=int(next(x for x in p if x!=9)>9)
    for i,q in enumerate(p):l,L[i]=divmod(q+l,10)
    for i in range(n-1,-1,-1):h,H[i]=divmod(p[i]+h,10)
    return tuple(L[i]+H[(i-g)%n] for i in range(n))
def longest(q,p,offset):
    n=len(p);a=b=run=0
    for i,x in enumerate(q):
        if x==p[(i-offset)%n]:
            run+=1
            if run>b-a:a=i-run+1;b=i+1
        else:run=0
    return a,b
def run(u=1,a=1,b=2,z=1,k=15,steps=3500):
    p=X+(9,)*a+Y+(9,)*b;P=len(p);off=len(A)+u
    q=A+(9,)*u+p*3+X+(9,)*a+Y+(9,)*z+B+(18,)*k;c=18
    seen={};balance=0;minbal=0
    for t in range(steps):
        lo,hi=longest(q,p,off)
        if hi-lo<P+2:print('body lost',t,hi-lo,P);return
        if all(x==9 for x in p):print('all-nine ring',t);return
        m=(hi-lo)//P-3;i=lo+P
        if m:
            l,h=ports(q,c)
            j=i+max(1,m)*P
            assert j<=hi and i>0
            assert l[i]==l[j] and h[i]==h[j]
            assert (q[i-1]+h[i])%10==(q[j-1]+h[j])%10
        if m>0:
            q=q[:i]+q[i+m*P:];balance+=m
        elif m<0:
            block=q[i:i+P]
            if len(block)!=P or hi-i<P:print('short',t);return
            q=q[:i]+block*(-m)+q[i:];balance+=m
        minbal=min(minbal,balance)
        if not any(x%2 for x in q):print('no odd witness',t);return
        key=(q,c,p)
        if key in seen:
            st,bb=seen[key]
            print('CANDIDATE CYCLE',st,t,'period growth',balance-bb,
                  'min balance',minbal,'len',len(q))
            return
        seen[key]=(t,balance)
        if t%250==0:
            print(t,'caps',lo,len(q)-(hi-m*P),'P',P,'balance',balance,
                  'w',len(q),'span',hi-lo,'non9',sum(x!=9 for x in p),flush=True)
        q,c,g=step(q,c);p=ringstep(p,g)
    print('no cycle',steps,'balance',balance,'min',minbal,'len',len(q))
if __name__=='__main__':run(*map(int,sys.argv[1:]))
