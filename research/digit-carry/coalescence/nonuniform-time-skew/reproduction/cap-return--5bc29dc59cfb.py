"""Fixed-clock ALL-WIDTH cap overapproximation. Not an all-time exclusion."""
from itertools import product
import sys
sys.set_int_max_str_digits(0)
def R(n):return int(str(n)[::-1])
def F(n):return n+R(n)
def cat(p,bs,s):return int(str(p)+''.join(f'{b:04d}' for b in bs)+str(s))
def T_for(D):
    M=cat(99,[990*d+99 for d in D],99)
    return F(F(F(M)))
def cap(n,L):
    s=str(n);assert len(s)>=2*L
    return (s[:L],s[-L:],len(s)%4)
def move(s,L):
    h,l,w=s;Q=10**L
    low=int(l)+int(h[::-1]);high=int(h)+int(l[::-1])
    low=f'{low%Q:0{L}d}'
    for c in (0,1):
        v=high+c;grow=int(v>=Q);p=str(v)
        assert len(p)==L+grow
        yield (p[:L],low,(w+grow)%4)
def init(L):
    r=(L+5)//4+1
    assert 2*r*4+7>=2*L
    return {cap(T_for(a+a[::-1]),L) for a in product((6,8),repeat=r)}
def targets(L):
    r=(L+5)//4+1
    N={cap(cat(18,[81*a+1089 for a in b+b[::-1]],18),L)
       for b in product(range(5,9),repeat=r)}
    M={cap(cat(199,[1782*(a-4) for a in b+b[::-1]],98),L)
       for b in product(range(5,9),repeat=r)}
    T=init(L);W={v for s in T for v in move(s,L)}
    return {'N':N,'M':M,'Q':T,'shift':W}
def c9possible(s,L):
    h,l,w=s
    if h[0]!='1':return False
    a=int(l[::-1])//9
    if len(str(a))!=L-1:return False
    modulus=10**(L-1)
    b=(pow(9,-1,modulus)*int(h[::-1]))%modulus
    c=(str(a),f'{b:0{L-1}d}',(w-1)%4)
    return (h[:L-1],l[-(L-1):],w) in move(c,L-1)
if __name__=='__main__':
    L=10;S=init(L);tg=targets(L)
    print('initial caps',len(S),'targets',[(k,len(v)) for k,v in tg.items()])
    for t in range(1,33):
        S={v for s in S for v in move(s,L)}
        hits={k:len(S&v) for k,v in tg.items() if S&v}
        broad=[s for s in S if c9possible(s,L)]
        print(t,len(S),hits,'C9 possible',len(broad),flush=True)
        assert not broad
        if t>=2:assert not hits
