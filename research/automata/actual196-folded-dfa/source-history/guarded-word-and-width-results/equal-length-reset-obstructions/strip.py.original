"""Generate the constant-strip paths using the literal folded carry convention."""
from pathlib import Path
import sys

def render(xs):
    return str(xs).replace(' ','')

def cen(v):
    return 'none' if v is None else f'some {v}'

def state(t):
    return '⟨'+','.join(str(i).lower() for i in t)+'⟩'

def word(w):
    return f'⟨{render(w[0])},{cen(w[1])}⟩'

def step(w):
    p,c=w
    a=p+([] if c is None else [c])+p[::-1]
    carry=[0]
    for x in a:
        carry.append((x+carry[-1])//10)
    d=[(x+y)%10 for x,y in zip(a,carry)]
    h=carry[-1]
    if h: d.append(h)
    q=[d[i]+d[-1-i] for i in range(len(d)//2)]
    k=2*d[len(q)] if len(d)%2 else None
    st=[(h,carry[i],carry[len(a)-i],d[len(a)-i] if h else -1,i>0) for i in range(len(p)+1)]
    return (q,k),st

def encode(x):
    s=str(x)
    n=len(s)//2
    return [int(s[i])+int(s[-1-i]) for i in range(n)],2*int(s[n]) if len(s)%2 else None

def decode(w):
    p,c=w
    return int(''.join(map(str,[min(x,9) for x in p]+([] if c is None else [c//2])+[max(0,x-9) for x in p[::-1]])))

def actual(num):
    x=196
    for _ in range(num+1):
        yield encode(x)
        x+=int(str(x)[::-1])

def padded(s,m):
    return [1]+[0]*m+[ord(x)-97 for x in s[:-1]],2*(ord(s[-1])-66)

def path(w,i):
    rows=[]
    while len(rows)<32:
        (v,st)=step(w)
        p,c=w
        if max(p+[c or 0])<=9 and p[0]>0: return rows
        if not 0<i<len(p) or st[i]!=st[i+1]: return None
        q,k=v
        b=[r[2] for r in st[1:]]
        rows.append((st[0][0],st[i],st[-1],b[:i],b[i+1:],q[i+1:len(p)],v))
        w=v
    return None

def strip(w,i):
    p,c=w
    return f'⟨{render(p[:i])},{p[i]},{render(p[i+1:])},{cen(c)}⟩'

def find(s,limit=18):
    for m in range(1,limit+1):
        for i in range(1,m+1):
            w=padded(s,m)
            rows=path(w,i)
            if rows:
                return m,i,w,rows
    raise ValueError(s)

def show(s):
    m,i,w,rows=find(s)
    print(s,m,i,len(rows),decode(w),word(w))
    for h,mid,last,l,r,em,v in rows:
        print(h,mid,last,strip(v,i))
    for extra in (0,1,6,100):
        x=decode(padded(s,m-1+extra))
        for _ in range(len(rows)+1): x+=int(str(x)[::-1])
        assert str(x)==str(x)[::-1]

if __name__=='__main__':
    for s in ['efoC','fsnE']:
        show(s)
