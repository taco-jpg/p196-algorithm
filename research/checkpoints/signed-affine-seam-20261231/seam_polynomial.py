"""Independent signed radix certificate for affine physical seams."""
from fractions import Fraction
from collections import defaultdict
from affine_seam import canonical,step,nonpal,expand,orbit

def poly(w):
    # 9*value = sum d*(10^(end)-10^(begin)); X=10^n.
    p=defaultdict(Fraction);a=b=0
    for d,c,e in w:
        p[a]-=d*Fraction(10)**b
        a+=c;b+=e
        p[a]+=d*Fraction(10)**b
    return {s:c for s,c in p.items() if c}

def add(*ps):
    v=defaultdict(Fraction)
    for p in ps:
        for s,c in p.items():v[s]+=c
    return {s:c for s,c in v.items() if c}

def shift(p,k):return {s:c*Fraction(10)**(s*k) for s,c in p.items()}
def reflect_slopes(w):
    D=sum(a for _,a,_ in w);s=0;cuts={0,D}
    for _,a,_ in w:s+=a;cuts.add(s);cuts.add(D-s)
    return cuts

def actual_slopes(w):
    s=0;out={0}
    for _,a,_ in w:s+=a;out.add(s)
    return out

def bulk(w):return [(d,a,b) for d,a,b in w if a]

def exact_trace(root,T):
    w,N=canonical(root);closure=reflect_slopes(w);rows=[w];ns=[N];cal=[]
    for i in range(T):
        h=nonpal(w,N)
        if h is None: return rows,ns,cal,False
        N=h
        v,N,g=step(w,N)
        assert poly(v)==add(poly(w),poly(w[::-1]))
        assert actual_slopes(v)<=closure
        rows.append(v);ns.append(N);cal.append(g);w=v
    h=nonpal(w,N)
    if h is not None: ns[-1]=max(ns[-1],h)
    return rows,ns,cal,h is not None

def folded_realize(q,center=None):
    # q is [(pair sum, coefficient, offset)], exterior to center.
    low=[(max(0,d-9),a,b) for d,a,b in q]
    high=[(min(9,d),a,b) for d,a,b in reversed(q)]
    return low+([] if center is None else [(center,0,1)])+high

if __name__=='__main__':
    # Two genuine bulk periods 6 and 2, and one persistent opposite-nine
    # stock (subject to the actual head carry). Interior is not a ring.
    q=[(11,0,1),(9,1,3),(6,2,4),(2,1,2),(12,1,5),(10,0,1)]
    root=folded_realize(q,4)
    rows,ns,cal,safe=exact_trace(root,60)
    print('q root:',q,'center digit 4')
    print('exact clocks',len(cal),'all-safe',safe,'lower bound',max(ns),'calendar',''.join('G' if g else 'F' for g in cal))
    for t in [0,1,2,3,6,12,24,36,48,60]:
        if t<len(rows):print(t,'width', (sum(a for _,a,_ in rows[t]),sum(b for _,_,b in rows[t])), 'bulk',bulk(rows[t]),'runs',len(rows[t]))
    # Independent extended family from initial symbolic scout.
    root=((9,1,1),(4,2,1),(8,1,1))
    rows,ns,cal,safe=exact_trace(root,300)
    print('extended:',len(cal),'all-safe',safe,'lower bound',max(ns),'growth',sum(cal),'last runs',len(rows[-1]))
