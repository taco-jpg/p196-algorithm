#!/usr/bin/env python3
"""Independent exact checker for a one-block growing folded-word macro.
No certificate is bundled. Run --self-test for integer/decimal cross-checks.
A successful certificate is a mathematical witness under the paper proof;
this Python checker is not a Lean kernel checker.
"""
import argparse, json, itertools

def valid(w):
    q,z=w
    return bool(q) and 1<=q[0]<=18 and all(isinstance(x,int) and 0<=x<=18 for x in q) and (z is None or isinstance(z,int) and 0<=z<=18 and z%2==0)

def trace(w):
    assert valid(w)
    q,z=w;m=len(q);low=[0];a=[]
    for x in q:
        c,d=divmod(x+low[-1],10);low.append(c);a.append(d)
    dcenter=None;h=[0]*(m+1)
    if z is None:h[m]=low[m]
    else:h[m],dcenter=divmod(z+low[m],10)
    b=[0]*m
    for i in range(m-1,-1,-1):h[i],b[i]=divmod(q[i]+h[i+1],10)
    g=h[0]
    states=tuple((g,low[i],h[i],(-1 if not g else (1 if i==0 else b[i-1])),i>0) for i in range(m+1))
    if g:
        out=tuple(a[i]+(1 if i==0 else b[i-1]) for i in range(m))
        v=(out,2*b[-1]) if z is None else (out+(b[-1]+dcenter,),None)
    else:v=(tuple(x+y for x,y in zip(a,b)),None if z is None else 2*dcenter)
    assert valid(v)
    return v,states

def bad(w):
    q,z=w;raw=q+(() if z is None else (z,))
    return all(x<=9 for x in raw) or (q[0]==11 and all(x in (0,11) for x in raw))

def insert(w,s,block,k=1):
    q,z=w
    assert 1<=s<=len(q) and k>=0 and block
    return q[:s]+tuple(block)*k+q[s:],z

def realize(w):
    q,z=w;assert valid(w)
    left=[min(9,x) for x in q];right=[x-l for x,l in zip(q,left)]
    digits=left+([] if z is None else [z//2])+right[::-1]
    return int(''.join(map(str,digits)))

def reverse(n):return int(str(n)[::-1])
def fold(n):
    s=tuple(map(int,str(n)));m=len(s)//2
    return tuple(s[i]+s[-i-1] for i in range(m)),2*s[m] if len(s)%2 else None

def verify(cert):
    root=(tuple(cert['pairs']),cert['center']);p=cert['period'];s0=cert['rootcut'];cuts=cert['cuts']
    assert valid(root) and isinstance(p,int) and p>0 and cuts
    assert 1<=s0 and s0+p<=len(root[0])
    B=root[0][s0:s0+p];w=root;old=s0;block=B
    for j in cuts:
        assert valid(w) and not bad(w), 'unsafe base phase'
        assert isinstance(j,int) and 1<=j and j+p<=len(w[0]), 'invalid cut'
        motif=w[0][j:j+p]
        assert insert(w,old,block)==insert(w,j,motif), 'pump transport failure'
        v,states=trace(w)
        assert states[j]==states[j+p], 'not an exact full-state loop'
        old=j;block=v[0][j:j+p];assert len(block)==p
        w=v
    gain=len(w[0])-len(root[0]);assert gain>0 and gain%p==0
    g=gain//p
    assert w==insert(root,s0,B,g), 'no actual return'
    assert insert(w,old,block)==insert(root,s0,B,g+1), 'parameter not transported at return'
    n=realize(root);seed=n+reverse(n)
    assert seed!=reverse(seed)
    return {'period_steps':len(cuts),'gain_pairs':gain,'gain_copies':g,'seed':str(seed)}

def self_test():
    num=loops=0
    for m in (1,2,3):
        for q0 in range(1,19):
            for tail in itertools.product(range(19),repeat=m-1):
                q=(q0,)+tail
                for z in (None,*range(0,19,2)):
                    w=(q,z);v,st=trace(w);n=realize(w);N=n+reverse(n)
                    assert fold(n)==w and fold(N)==v
                    assert bad(w)==(N==reverse(N));num+=1
                    for p in range(1,m):
                        for s in range(1,m-p+1):
                            if st[s]!=st[s+p]:continue
                            B=q[s:s+p];C=v[0][s:s+p]
                            for k in (1,2):
                                assert trace(insert(w,s,B,k))[0]==insert(v,s,C,k)
                            loops+=1
    print(f'Exact integer cross-checks: {num}; loop-pump checks: {loops}; passed.')

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('certificate',nargs='?');ap.add_argument('--self-test',action='store_true');args=ap.parse_args()
    if args.self_test:self_test()
    if args.certificate:print(json.dumps(verify(json.load(open(args.certificate))),indent=2))
