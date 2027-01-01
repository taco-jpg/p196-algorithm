"""Original decimal reverse-and-add periodic-stock quotient.
Paper-proved certificate criterion; Python implementation not Lean-checked.
No successful all-time cycle is included in this checkpoint.
"""
from dataclasses import dataclass
from random import Random

K = 4

@dataclass(frozen=True)
class Word:
    q: tuple[int, ...]
    center: int | None  # actual digit; original Lean Word.center is twice this

    def __post_init__(self):
        assert self.q and 1 <= self.q[0] <= 18
        assert all(0 <= a <= 18 for a in self.q)
        assert self.center is None or 0 <= self.center <= 9

    def realize(self):
        hi = [min(9,a) for a in self.q]
        lo = [a-b for a,b in zip(self.q,hi)]
        digits = hi + ([] if self.center is None else [self.center]) + lo[::-1]
        return int(''.join(map(str,digits)))


def fold(n):
    d = tuple(map(int,str(n)))
    return Word(tuple(d[i]+d[-1-i] for i in range(len(d)//2)),
                d[len(d)//2] if len(d)%2 else None)


def step(w):
    """Return actual output, physical carry bits, exact digits (LSD first)."""
    Q = w.q + (() if w.center is None else (2*w.center,)) + w.q[::-1]
    C = [0]
    D = []
    for a in Q:
        c,d = divmod(a+C[-1],10)
        C.append(c)
        D.append(d)
    g = C[-1]
    if g:
        D.append(g)
    assert D[-1] > 0
    n = len(D)
    out = Word(tuple(D[i]+D[-1-i] for i in range(n//2)),
               D[n//2] if n%2 else None)
    return out, C, tuple(D), g


def loop_at(w,C,D,g,i,p):
    L = 2*len(w.q)+(w.center is not None)
    return (0 < i and i+p <= len(w.q) and C[i]==C[i+p]
            and C[L-i]==C[L-i-p]
            and (not g or D[L-i]==D[L-i-p]))


@dataclass(frozen=True)
class Stock:
    P: tuple[int, ...]
    B: tuple[int, ...]
    S: tuple[int, ...]
    center: int | None

    def word(self,k=0):
        assert self.B and K+k>=1
        return Word(self.P+self.B*(K+k)+self.S,self.center)


def quotient(s):
    """One exact family edge: F(s.word(k)) folds to nxt.word(k+delta)
    for k>=0 and k+delta>=0; the palindrome flag is exact for all such k.
    """
    w = s.word()
    p = len(s.B)
    i = len(s.P)+p
    out,C,D,g = step(w)
    assert loop_at(w,C,D,g,i,p)
    q = out.q
    # Maximal p-periodic region containing the emitted designated block.
    l,r = i,i+p
    while l and q[l-1]==q[l-1+p]:
        l-=1
    while r<len(q) and q[r]==q[r-p]:
        r+=1
    m = (r-l)//p
    nxt = Stock(q[:l],q[l:l+p],q[l+m*p:],out.center)
    delta = m-K
    assert m>=1 and nxt.word(delta)==out
    return nxt,delta,D==D[::-1],g


def cycle_certificate(phases):
    """If a nonempty cycle passes, return a finite positive Lychrel witness
    under the accompanying paper proof. No candidate is supplied here.
    """
    assert phases
    pref=0
    minimum=0
    grows=0
    p=len(phases[0].B)
    for s,t in zip(phases,phases[1:]+phases[:1]):
        assert len(s.B)==p
        nxt,d,pal,g=quotient(s)
        assert nxt==t and not pal
        pref+=d
        minimum=min(minimum,pref)
        grows+=g
    # Conservation: decimal length gains G at every ordinary step.
    assert 2*p*pref==grows and pref>=0
    # A zero-growth cycle would contradict strictly increasing positive n;
    # reject it explicitly rather than claiming a witness from inconsistent data.
    assert pref>0
    k0=-minimum
    n=phases[0].word(k0).realize()
    return n+int(str(n)[::-1]), k0, pref


def controls(trials=20000):
    rng=Random(19620261236)
    count=0
    palcount=0
    grows=0
    for j in range(trials):
        p=rng.randrange(1,13)
        P=tuple(rng.randrange(19) for _ in range(rng.randrange(1,15)))
        if P[0]==0:
            P=(1,)+P[1:]
        B=tuple(rng.randrange(19) for _ in range(p))
        if j%4==0: B=(9,)*p
        if j%4==1: B=tuple(rng.choice((0,9,18)) for _ in range(p))
        S=tuple(rng.randrange(19) for _ in range(rng.randrange(15)))
        c=rng.choice([None]+list(range(10)))
        s=Stock(P,B,S,c)
        nxt,delta,pal,g=quotient(s)
        for k in (0,max(0,-delta),max(0,-delta)+1,max(0,-delta)+3, max(0,-delta)+9):
            # Test the quotient formula against the ordinary integer operation,
            # including cases with leading/trailing zeros in the digit halves.
            n=s.word(k).realize()
            N=n+int(str(n)[::-1])
            assert fold(N)==nxt.word(k+delta)
            assert (str(N)==str(N)[::-1])==pal
            assert len(str(N))-len(str(n))==g
            count+=1
            palcount+=pal
            grows+=g
    print(f'controls={count} families={trials} palindromic_outputs={palcount} growing_outputs={grows} seed=19620261236')


if __name__=='__main__':
    controls()
