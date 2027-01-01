from fractions import Fraction

MIN = [0,-1,-1,-2,-2,-2,-2,-3,-3,-3,-3,-3,-3,-3,-3,-4,-4,-4]
MAX = [-3,-2,-2,-1,-1,-1,-1,-1,-1,-2,0,0,0,0,0,0,0,0]

def edges(q):
    for c in (0,1):
        s=q+c; g=int(s>=10)
        yield (1+q%10 if g else q+s,g,1 if g else s)

def tight_cycles(H, cost):
    adj={q:set() for q in range(1,19)}
    labels={}
    for q in adj:
        for p,g,a in edges(q):
            assert cost(g)>=H[p-1]-H[q-1]
            if cost(g)==H[p-1]-H[q-1]:
                adj[q].add(p); labels[q,p]=a
    found=set()
    def dfs(start,path):
        for p in adj[path[-1]]:
            if p==start: found.add(tuple(path))
            elif p>start and p not in path: dfs(start,path+[p])
    for q in adj: dfs(q,[q])
    return sorted((c,tuple(labels[q,p] for q,p in zip(c,c[1:]+c[:1]))) for c in found)

assert tight_cycles(MIN,lambda g:4*g-1)==[((1,2,5,10),(1,3,5,1))]
assert tight_cycles(MAX,lambda g:1-2*g)==[((8,17),(9,1)),((9,18),(9,1))]
print('PASS 72 head inequalities, exact tight simple cycles and leading labels')

def rev(x,w=None):
    s=str(x)
    if w is not None:
        assert len(s)<=w
        s=s.zfill(w)
    return int(s[::-1])

def F(x):return x+rev(x)

states=0; fixed_edges=0; matched=0
for k in range(1,4):
    P=10**k
    for w in range(k,3*k+3):
        W=10**w
        for b in range(1,P-1):
            r=rev(b,k); Z,rho=divmod(r*W,P-1)
            a=rev(rho,k)
            ell=len(str(Z))-len(str(Z).rstrip('9'))
            assert ell<k
            assert (10**w*a-b)%(P-1)==0
            for eps in (0,1):
                Y=rev(Z+eps,w); bp=b+rho-eps*(P-1)
                eta=eps*(Fraction(11,10**(ell+1))-1)
                alpha=Fraction(a,P-1)+eta
                assert Y==alpha*W-Fraction(b,P-1)
                if not (W//10<=Y<W and 0<=bp<P):continue
                N=P*Y+b
                assert F(N)==P*F(Y)+bp
                assert F(Y)==(alpha+Fraction(r,P-1))*W-Fraction(bp,P-1)
                if w>=k+1:
                    assert Y%10==b%10
                    matched+=1
                states+=1
                Yp=F(Y); wp=len(str(Yp)); Wp=10**wp; g=wp-w
                if not (1<=bp<=P-2):continue
                rp=rev(bp,k); Zp,rhop=divmod(rp*Wp,P-1)
                if rev(Yp) not in (Zp,Zp+1):continue
                ep=rev(Yp)-Zp; ap=rev(rhop,k)
                lp=len(str(Zp))-len(str(Zp).rstrip('9'))
                etap=ep*(Fraction(11,10**(lp+1))-1)
                j=(10**g*ap-a-r)//(P-1)
                assert 10**g*ap-a-r==j*(P-1)
                assert 10**g*etap==eta-j
                fixed_edges+=1
assert (states,fixed_edges,matched)==(8470,4214,7562)
print('PASS fixed-gap identities:',states,'source states;',fixed_edges,'successor-admissible edges;',matched,'last-digit matches')
