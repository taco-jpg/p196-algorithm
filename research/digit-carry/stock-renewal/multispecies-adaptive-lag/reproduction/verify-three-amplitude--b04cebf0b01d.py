"""Actual eight-clock extension to all three amplitudes 6, 7, 8.
The first/last plateau has length at least two. No horizon search.
"""
from random import Random
from verify import rev, dec, block, raw, normalize

def relay(x):
    k=len(x); h=k//2; a=[int(v>=5) for v in x]; j=a.index(1)
    assert k%2==0 and x[0]==0 and j>=2
    assert all(x[i]+x[k-1-i]==7 and a[i]+a[k-1-i]==1 for i in range(k))
    assert all((x[i]-x[i-1],a[i]-a[i-1]) in [(0,0)]+[(s*m,s) for s in (-1,1) for m in (6,7,8)] for i in range(1,k))
    assert any(a[i]<a[i-1] for i in range(1,k))
    d=[v+1 if v>=0 else -9 for v in x[:h]];d += [-v for v in d[::-1]]
    sig=[int(v<0) for v in d]
    assert [v+9*s-1 for v,s in zip(d,sig)]==x
    B=[10*max(-v,0)+max(v,0) for v in d[:h]]; B[0]=89; B += [99-v for v in B[::-1]]
    n=block(B)
    def flat(v,b,e):
        L=[e]+[9+v[i]-v[i-1]+b[i-1]-10*b[i] for i in range(1,k)]
        H=[9*(1-c) for c in b]
        assert all(0<=z<=9 for z in L+H)
        return dec([z for pair in zip(L,H) for z in pair]+[e+b[-1]])
    L=[x[i]+sig[i]+(sig[i-1] if i else 0) for i in range(k)]
    H=[9-x[i]-2*sig[i] for i in range(k)]
    assert all(0<=z<=9 for z in L+H)
    n1=dec([z for pair in zip(L,H) for z in pair]+[1])
    n2=flat(x,a,1)
    n3=flat([2*v-11*b for v,b in zip(x,a)],a,3)
    n4=flat([4*v-33*b for v,b in zip(x,a)],[1-b-int(i<j) for i,b in enumerate(a)],7)
    delta=[0]+[8*(x[i]-x[i-1])-55*(a[i]-a[i-1]) for i in range(1,k)]
    assert all(delta[i] in (-9,-7,-1,0,1,7,9) for i in range(k))
    c={j-1:0}; B5=[94]+[99]*(j-1)
    for i in range(j,k-j):
        c[i]=int(delta[i]>0) if delta[i] else c[i-1]
        B5.append(99+delta[i]+c[i-1]-100*c[i])
    B5 += [88+delta[j]+c[k-j-1]]+[99]*(j-1)+[15]
    assert len(B5)==k+1 and all(0<=v<=99 for v in B5)
    n5=block(B5)
    pairs=[(B5[i]%10+B5[k-i]//10,B5[i]//10+B5[k-i]%10) for i in range(k+1)]
    for i in range(j+1,k-j):
        u=18+delta[i]+c[i-1]-10*c[i]-9*c[k-i]
        v=18+delta[i]+c[k-i-1]-9*c[i]-10*c[k-i]
        assert pairs[i]==(u,v)
        if delta[i]==0: assert u==v==18-9*(c[i]+c[k-i])
        else:
            s=int(delta[i]>0); assert c[i]==c[k-i]==s
            assert (u,v)==(18+delta[i]+c[i-1]-19*s,18+delta[i]+c[k-i-1]-19*s)
            assert abs(u-v)<=1
    q6=[z for pair in pairs for z in pair]
    n6,_=normalize(q6)
    B6=[n6//100**i%100 for i in range(k+1)]
    assert B6[0]==45 and B6[k]==65 and B6[1]==99 and B6[k-1] in (98,99)
    n7,_=normalize(raw(n6))
    B7=[n7//100**i%100 for i in range(k+1)]
    assert B7[0]==1 and B7[k]==20 and B7[1]%10==9
    q7=raw(n7); assert q7[:4]==[2,2,9,q7[3]] and q7[3] in (17,18)
    n8,_=normalize(q7)
    rows=[n,n1,n2,n3,n4,n5,n6,n7,n8]
    assert all(v!=rev(v) for v in rows)
    assert all(u+rev(u)==v for u,v in zip(rows,rows[1:]))
    assert ''.join('G' if len(str(v))>len(str(u)) else 'F' for u,v in zip(rows,rows[1:]))=='GFFFGFGF'
    return rows, len({abs(x[i]-x[i-1]) for i in range(1,k) if x[i]!=x[i-1]})

V=(-1,0,1,2,5,6,7,8)
adj={v:[w for w in V if w==v or 6<=abs(w-v)<=8] for v in V}
def mirrored(z):
    if z[-1] not in (0,7):return None
    x=z+[7-v for v in z[::-1]]
    a=[int(v>=5) for v in x]
    return x if any(a[i]<a[i-1] for i in range(1,len(a))) else None

def main():
    count=three=0;ex=None;walks=[[0,0]]
    for h in range(3,10):
        walks=[z+[v] for z in walks for v in adj[z[-1]]]
        for z in walks:
            x=mirrored(z)
            if x:
                rows,s=relay(x);count+=1;three+=s==3
                if s==3 and ex is None:ex=(x,rows)
    rnd=Random(1969676)
    for _ in range(200):
        z=[0,0]
        for _ in range(rnd.randrange(12,35)):
            v=rnd.choice(adj[z[-1]]);z.extend([v]*rnd.randrange(1,10))
        while z[-1] not in (0,7):z.append(rnd.choice(adj[z[-1]]))
        x=mirrored(z)
        if x:
            rows,s=relay(x);count+=1;three+=s==3
    print(dict(cases=count,all_three_amplitudes=three,transitions=8*count,safe_rows=9*count,calendar='GFFFGFGF'))
    print('first three-amplitude example:',ex)
if __name__=='__main__':main()
