"""Independent integer replay of the symbolic multilevel GFFFGFGF relay.
No horizon search: enumerate small graph walks and sample long nonuniform plateaus.
"""
from itertools import product
from random import Random

def rev(n): return int(str(n)[::-1])
def dec(d): return sum(v*10**i for i,v in enumerate(d))
def block(B): return sum(v*100**i for i,v in enumerate(B))
def bits(n): return [int(c) for c in str(n)[::-1]]
def raw(n):
    d=bits(n); return [u+v for u,v in zip(d,d[::-1])]
def normalize(q):
    c=0; d=[]; carries=[0]
    for v in q:
        c,z=divmod(v+c,10);d.append(z);carries.append(c)
    if c:d.append(c)
    return dec(d),carries

def relay(x,a):
    k=len(x); j=a.index(1); h=k//2
    assert k%2==0 and x[0]==0 and a[0]==0
    assert all(x[i]+x[k-1-i]==7 and a[i]+a[k-1-i]==1 for i in range(k))
    assert all((x[i]-x[i-1],a[i]-a[i-1]) in [(0,0),(7,1),(8,1),(-7,-1),(-8,-1)] for i in range(1,k))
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
    e=[0]+[x[i]-x[i-1]-7*(a[i]-a[i-1]) for i in range(1,k)]
    f=e[j];assert f in (0,1)
    B5=[94]+[99]*(j-1)+[99*(1-a[i])+8*e[i] for i in range(j,k-j)]+[89+8*f]+[99]*(j-1)+[15]
    B6=[45]+[99]*(j-1)+[99-11*f]
    B6 += [10*(9*a[i-1]+8*e[i])+a[i]+8*a[i-1]+8*e[i] for i in range(j+1,k-j)]
    B6 += [90-12*f]
    B6 += ([98+f]+[99]*(j-2)) if j>=2 else []
    B6 += [64+int(j>=2 or f==1)]
    assert len(B5)==len(B6)==k+1
    n5,n6=block(B5),block(B6)
    q0=8+int(j>=2 or f==1)
    pairs=[(11,q0)]
    pairs += [(18,17 if i==j-1 and f==0 else 18) for i in range(1,j)]
    pairs += [(18,9) if f==0 else (15,16)]
    r={i:9-8*(a[i]-a[i-1])+16*e[i] for i in range(j+1,k-j)}
    pairs += [(r[i],r[i]) for i in range(j+1,k-j)]
    pairs += [(9,18) if f==0 else (16,15)]
    pairs += [(17 if i==k-j+1 and f==0 else 18,18) for i in range(k-j+1,k)]
    pairs += [(q0,11)]
    q=[z for p in pairs for z in p]
    assert q==raw(n6)
    n7,c=normalize(q); t=[c[2*i+1] for i in range(k+1)]; b=[c[2*i+2] for i in range(k+1)]
    assert b[j]==1 and b[k-j]==1
    assert all(t[i]==b[i] for i in r)
    E=[b[i]+b[k-i]-t[i]-t[k-i] for i in range(k+1)]
    w=[pairs[i][0]-10*t[i]+b[k-i] for i in range(k+1)]
    p=[sum(pairs[i])+t[i]+t[k-i]-10*(b[i]+b[k-i]) for i in range(k+1)]
    q7=raw(n7)
    assert q7[0]==q7[-1]==2
    assert q7[1::2]==p
    assert all(q7[2*i]==p[i-1]+w[i]-w[i-1]+11*E[i-1] for i in range(1,k+1))
    assert all(E[i]==0 for i in range(k+1) if i not in (j,k-j))
    assert E[j]==E[k-j]==(1-b[k-j-1])*(1-f)
    for i,v in r.items():
        if v!=9:
            assert p[i]==(2 if v==1 else 16)
            assert w[i]==(1 if v==1 else 8)
        else:
            assert p[i]==18-9*(b[i]+b[k-i])
    n8,c8=normalize(q7)
    t8=[c8[2*i+1] for i in range(k+1)]; b8=[c8[2*i+2] for i in range(k+1)]
    E8=[b8[i]+b8[k-i]-t8[i]-t8[k-i] for i in range(k+1)]
    # Only assert interior cluster formula where both neighbors are central.
    for i in range(j+2,k-j-1):
        v=r[i]
        if v==9: assert E8[i]==0
        else:
            nu=int(r[i-1]!=v)+int(r[i+1]!=v)
            assert E8[i]==(1 if v==17 else -1)*nu
    q8=raw(n8)
    p8=[2*p[i]+t8[i]+t8[k-i]-10*(b8[i]+b8[k-i]) for i in range(k+1)]
    assert p8==q8[1::2]
    # Generalized flat derivative formula including prior ledger.
    w8=[2*w[i]-10*t8[i]+b8[k-i] for i in range(k+1)]
    assert all(q8[2*i]==p8[i-1]+w8[i]-w8[i-1]+11*(2*E[i-1]+E8[i-1]) for i in range(1,k+1))
    rows=[n,n1,n2,n3,n4,n5,n6,n7,n8]
    assert all(v!=rev(v) for v in rows)
    assert all(u+rev(u)==v for u,v in zip(rows,rows[1:]))
    assert ''.join('G' if len(str(v))>len(str(u)) else 'F' for u,v in zip(rows,rows[1:]))=='GFFFGFGF'
    return rows,any(r[i]!=9 and r.get(i+1)==r[i] for i in r),len(set(x))

adj={-1:[-1,7],0:[0,7,8],7:[7,-1,0],8:[8,0]}
def mirrored(z):
    x=z+[7-v for v in z[::-1]]
    a=[int(v>=7) for v in x]
    if z[-1] not in (0,7) or not any(a[i]<a[i-1] for i in range(1,len(a))): return None
    return x,a

def main():
    count=multi=merge=0; ex=None; walks=[[0]]
    for h in range(2,10):
        walks=[z+[v] for z in walks for v in adj[z[-1]]]
        for z in walks:
            m=mirrored(z)
            if m:
                rows,co,s=relay(*m);count+=1;multi+=s>2;merge+=co
                if co and s>2 and ex is None:ex=(m,rows)
    rnd=Random(196967)
    for _ in range(200):
        z=[0]
        for _ in range(rnd.randrange(15,40)):
            v=rnd.choice(adj[z[-1]]);z.extend([v]*rnd.randrange(1,10))
        if z[-1] not in (0,7):z.append(7 if z[-1]==-1 else 0)
        m=mirrored(z)
        if m:
            rows,co,s=relay(*m);count+=1;multi+=s>2;merge+=co
    print(dict(cases=count,multilevel=multi,adaptive_merges=merge,transitions=8*count,safe_rows=9*count,calendar='GFFFGFGF'))
    print('first adaptive example:',ex[0],ex[1])
if __name__=='__main__':main()
