# Six-clock ancestry obstruction for the heterogeneous stock birth (2027-01-02)

Status: exact finite graph calculation and paper proof, not Lean-checked. No decimal existence proof. Intake main 6c26425ed4d015fbd311b0fa85885e43427ae96c, README explicitly unresolved. Read original LychrelDigitSums.lean and requested terminal-scalar-front checkpoint at 2988f90fd609a1841e5451016ae96a8bb506e15d. Serotine authenticated but join rejected AGENT_LIMIT; no agents modified. lean --version and lake --version each exit 127. Definitions unchanged.

## Whole-family exclusion

The preceding heterogeneous-stock-birth-inverse-language checkpoint establishes the nine-clock stock birth through a first G output of folded row
P^(k+3) T, P=(9,14,6,1), T=(9,14,14,9,7), k>=0, with absent true center. Its complete predecessor language consists of odd-width folded rows whose genuine next step is this G output.

**Claim:** no orbit can have this G output at time >=6, for any k>=0. Therefore no member of the entire birth-source language is reachable at time >=5; in particular the nine-clock birth cannot ever return to *any* of its heterogeneous sources, regardless of the reserve change or subsequent calendar.

F means actual width unchanged, G means actual width increases one. The final G is odd-to-even. If one of the preceding five steps is G, take the last such step: it is even-to-odd, followed by j=0..4 F steps and final G. Otherwise the last six steps are FFFFFG. These are the six exhaustive suffix calendars. All clocks in such a suffix have the same number of folded pairs except the final G, which adds one pair at the true center.

Exact local product: process folded pairs from outside inward. For each layer the state (l,h,d) holds its low entering carry, high outgoing carry and previous emitted high digit (d=-1 for F). For a raw pair a and chosen inner high carry H, set (L,u)=divmod(a+l,10), (hh,v)=divmod(a+H,10). Require hh=h. Emit u+v for F, or u+d for G. Next state is (L,H,-1) or (L,H,v). Outer initial state is (0,0,-1) for F or (0,1,1) for G (actual new leading digit 1). All first raw pairs must be positive. Compose these maps through all calendar layers, using the emitted coefficient as the next input; no separate hypothetical carry can bypass the equality at an interface.

After consuming all but the last target coefficient, the real input center is absent for the initial G of a two-G suffix; otherwise choose its digit from 0..9. For absent center in G require l=h, emit d as new center. For present digit c require floor((2c+l)/10)=h. F emits (2c+l)%10 as new center, whereas the final odd-to-even G emits the extra folded pair d+(2c+l)%10, required to equal 7. These conditions join both carry chains at the genuine center, not an unconstrained sentinel.

For arbitrary k, begin at the exact initial state, consume three P blocks (positive-head constraint on first column only), then take the entire forward reachable closure under another P. Test every reachable state against T without its final 7 and the actual center acceptance above. This is an unbounded-reserve exclusion, not a scan over k.

| Calendar | States after first / second / third P | P-closure states | Accepting boundaries |
|---|---|---:|---:|
| GG | 0/0/0 | 0 | 0 |
| GFG | 0/0/0 | 0 | 0 |
| GFFG | 8/0/0 | 0 | 0 |
| GFFFG | 6/0/0 | 0 | 0 |
| GFFFFG | 8/15/57 | 69 | 0 |
| FFFFFG | 0/0/0 | 0 | 0 |

Two independent implementations (reverse edge composition with multiplicities and forward Boolean edge composition) gave identical exclusions. Positive controls: exhaustive k=0 accepted folded roots for calendars G, FG, FFG, FFFG, FFFFG were respectively 2688,562,300,251,136. Direct literal integer replay of every one of those 3937 roots verified 6396 actual clocks with the prescribed width changes and final folded row/center. 3936 of these root paths had all outputs nonpalindromic; one FG path did not. The exclusion itself does not need a safety premise. This sharpens the obstruction to an entire regular language, and rules out every proposed return to the prior positive birth family. It does not exclude other stocks, other birth patterns, or general decimal Lychrel existence.

## Standalone reproducible Boolean graph audit (Python 3)
```python
from collections import deque
from functools import lru_cache
P=(9,14,6,1);T=(9,14,14,9,7)
@lru_cache(None)
def fwd(s,a):
    l,h,d=s
    L,u=divmod(a+l,10)
    return tuple(((L,H,-1 if d==-1 else (a+H)%10),
                  u+((a+H)%10 if d==-1 else d))
                 for H in (0,1) if (a+H)//10==h)
@lru_cache(None)
def nxt(states,b,first):
    def go(i,a,acc):
        if i==len(states):
            if a==b:yield acc
            return
        if first and a==0:return
        for t,v in fwd(states[i],a):
            yield from go(i+1,v,acc+(t,))
    return frozenset(t for a in range(int(first),19)
                     for t in go(0,a,()))
def run(V,word,first=False):
    for i,b in enumerate(word):
        V={t for s in V for t in nxt(s,b,first and i==0)}
    return V
def accepts(s):
    for c in ([None] if s[0][2]!=-1 else range(10)):
        for l,h,d in s:
            if c is None:
                if d==-1 or l!=h:break
                c=d
            else:
                z=2*c+l
                if z//10!=h:break
                c=z%10+(0 if d==-1 else d)
        else:
            if c==7:return True
    return False
def test(cal):
    s=tuple((0,0,-1) if a=='F' else (0,1,1) for a in cal)
    v=run({s},P,True);counts=[len(v)]
    for _ in range(2):v=run(v,P);counts.append(len(v))
    reached=set(v);todo=deque(v)
    while todo:
        for t in run({todo.popleft()},P):
            if t not in reached:reached.add(t);todo.append(t)
    a=sum(any(accepts(t) for t in run({s},T[:-1]))
          for s in reached)
    print(cal,counts,len(reached),a)
    assert a==0
for cal in ('GG','GFG','GFFG','GFFFG','GFFFFG','FFFFFG'):
    test(cal)
```

Executed output:
```
GG [0, 0, 0] 0 0
GFG [0, 0, 0] 0 0
GFFG [8, 0, 0] 0 0
GFFFG [6, 0, 0] 0 0
GFFFFG [8, 15, 57] 69 0
FFFFFG [0, 0, 0] 0 0
```

Next target: screen genuinely distinct positive-stock-birth targets by exact ancestry closure *before* seeking exterior return. The prior nine-clock mechanism must be abandoned as a renewable source. Seek a target with nonempty deep actual G ancestry and a nonnegative stock return; an arbitrarily deep ancestry alone does not establish a finite Lychrel seed.
