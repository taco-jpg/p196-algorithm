#!/usr/bin/env python3
"""One structurally reduced actual scalar14 two-ended stock. Exact arbitrary-k
single-cell carry-loop induction, true center, real clock, 128 fixed phases.
Usage python3 scalar_guard_contact.py parity_alias.py (blob283dbe... phys).
No cap/phase/N grid; stop at first normalized same-shape return or fixed limit.
"""
import importlib.util,sys,json
sp=importlib.util.spec_from_file_location('p',sys.argv[1]);M=importlib.util.module_from_spec(sp);sp.loader.exec_module(M)
phys=M.phys;REP=9;LIMIT=128;CAP=128
def integer(q,c):
    a=[min(9,x) for x in q];b=[x-y for x,y in zip(q,a)]
    return int(''.join(map(str,a+([] if c is None else [c//2])+b[::-1])))
def raw(n):
    s=str(n);return tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2)),None if len(s)%2==0 else 2*int(s[len(s)//2])
def good(q,c):
    hi=any(x>9 for x in q) or (c is not None and c>9)
    nonexc=any(x>9 and x!=11 for x in q) or (c is not None and c>9)
    return nonexc or hi and (q[0]!=11 or any(x not in (0,11) for x in q[1:]) or c not in (None,0))
def norm(q,c,j):
    x=q[j];a=j;b=j+1
    while a and q[a-1]==x:a-=1
    while b<len(q) and q[b]==x:b+=1
    return (q[:a],x,q[b:],c),b-a
def row(S,k):
    A,x,B,c=S;return A+(x,)*k+B,c
def replay(log,k0):
    if not log:return None
    S,d,g,po=log[0];q,c=row(S,k0+d);n=integer(q,c);seed=n
    for t,(S,d,g,po) in enumerate(log):
        q,c=row(S,k0+d);assert raw(n)==(q,c),(t,'literal mismatch')
        if str(n)==str(n)[::-1]:return {'safe':False,'pal_age':t,'pal':str(n),'seed':str(seed)}
        if g is None:break
        Y,C,gg,_=phys(q,c);assert gg==g;n+=int(str(n)[::-1]);assert raw(n)==(Y,C)
    return {'safe':str(n)!=str(n)[::-1],'seed':str(seed),'checks':len(log),'last':str(n)}
def main():
    S=((13,2,7),4,(7,2),2);d=0;mn=4;seen={};log=[]
    def done(status,t,extra={}):
        print(json.dumps({'status':status,'age':t,'delta':d,'min_k':mn,'literal':replay(log,mn),'log':log,**extra}))
    for t in range(LIMIT+1):
        A,x,B,c=S
        if len(A)+len(B)>CAP:done('UNKNOWN fixed cap128',t);return
        if S in seen:
            a,d0=seen[S];gain=d-d0
            log.append((S,d,None,None));cert=replay(log[a:],mn)
            if gain>0:
                assert gain%9==0 and (t-a)%6==0
                assert cert['safe']
                done('POSITIVE exact all-repetition growing stock recurrence, independent formal check pending',t,{'entry':a,'period':t-a,'stock_gain':gain,'cycle':log[a:],'cycle_literal':cert});return
            done('exact finite-timer normalized return, not growth',t,{'entry':a,'period':t-a,'stock_gain':gain,'cycle_literal':cert});return
        seen[S]=t,d
        mn=max(mn,REP-d)
        q,c=row(S,REP);j=len(A)+REP//2;n=integer(q,c);assert raw(n)==(q,c)
        Y,C,g,P=phys(q,c);nn=n+int(str(n)[::-1]);assert raw(nn)==(Y,C)
        if not good(q,c) or str(n)==str(n)[::-1] or str(nn)==str(nn)[::-1]:
            log.append((S,d,g,None));done('actual unsafe symbolic row',t,{'next_pal_example':str(nn)==str(nn)[::-1]});return
        if t==LIMIT:
            log.append((S,d,None,None));done('UNKNOWN fixed clock128',t);return
        if not (P[j-1]==P[j]==P[j+1]):done('stock full-port loop failure',t);return
        YY,CC,gg,_=phys(q[:j]+(x,)+q[j:],c)
        assert CC==C and gg==g and YY==Y[:j]+(Y[j],)+Y[j:]
        S2,k2=norm(Y,C,j)
        assert S2[1]==2*(x-9*int(x>=10)),('scalar cycle failure',t,S)
        assert k2>=1 and row(S2,k2+1)==(YY,C)
        log.append((S,d,g,P[j]))
        if t==0:
            assert (Y,C,g)==((4,6,9,11)+(8,)*(REP-1)+(11,9,4),None,1)
        if t==1:
            assert (Y,C,g)==((8,13,9,2,17)+(16,)*(REP-2)+(17,2,9,9),None,0)
        if t==2:
            assert (Y,C,g)==((17,6,9,6,15)+(14,)*REP+(15,5,18,18),None,0)
        d+=k2-REP;S=S2
if __name__=='__main__':main()
