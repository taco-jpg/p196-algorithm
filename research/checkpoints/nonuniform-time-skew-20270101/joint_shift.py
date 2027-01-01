"""Exact fixed-width joint same-next solver. Restricted selector, not an orbit invariant."""
from collections import deque
import sys
sys.set_int_max_str_digits(0)
def R(n):return int(str(n)[::-1])
def F(n):return n+R(n)
def cat(p,bs,s):return int(str(p)+''.join(f'{b:04d}' for b in bs)+str(s))
def q(n):return [int(a)+int(b) for a,b in zip(str(n)[::-1],str(n))]
def solve(V,S):
    u=q(V);v=q(S);e=len(u);j=len(v)-e
    if not 0<j<e:return None
    y=[None]*e;todo=deque()
    def setd(i,d):
        if not 0<=d<=9:return False
        if y[i] is None:y[i]=d;todo.append(i);return True
        return y[i]==d
    for i in range(j):
        if not setd(e-1-i,v[i]):return None
    while todo:
        i=todo.popleft()
        if not setd(e-1-i,u[i]-y[i]):return None
        p=e-1-j-i
        if p>=0 and not setd(p,v[i+j]-y[i]):return None
    if None in y or y[-1]==0:return None
    n=int(''.join(map(str,y[::-1])))
    assert F(n)==F(V) and F(10**j*n)==F(S)
    return n,j
def orbit(n,k):
    a=[n]
    for i in range(k):a.append(F(a[-1]))
    return a
if __name__=='__main__':
    Dsamples=[[6,8,6],[8,6,8],[6,6,8,8,6,6],[8,6,8,6,8],
              [6]*8+[8]*7+[6]*8,[8]*7+[6]*8+[8]*7,
              [2,6],[2,6,8,6,6],[6,4],[6,2,4,2,4]]
    K=60
    for D in Dsamples:
        M=cat(99,[990*d+99 for d in D],99)
        a=orbit(M,K+1);res={}
        for i in range(1,K):
            for t in range(i+1,min(K,i+30)):
                if any(x==R(x) for x in a[i:t+1]):break
                z=solve(a[i],a[t])
                if z:res[i,t]=z[1]
        print('D',D,'matches',res,flush=True)
        assert res.get((1,3))==2
