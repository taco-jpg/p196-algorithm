# Free-calendar return criterion and P53 direct true-center closure (2026-12-31)

**Status: OPEN. Paper argument and computed graph closure, NOT Lean-verified. No decimal Lychrel seed is asserted.**

Original goal: `Lychrel196.DecimalLychrelExistence`. Original port equations: `lean/P196/FoldedCarryTransducer/Definitions.lean`. P53 input profile from `research/checkpoints/p53-t8-direct-closure/p53_t8_direct_closure.py`.

## One-stock quotient: sufficient exact return criterion

Use full symmetric coefficient rows Q, units first, with 0<=q<=18, first q>0, and an actual even coefficient at an odd-length center. Normalize Q by c[0]=0, (c[i+1],D[i])=divmod(Q[i]+c[i],10), appending g=c[L] iff g=1. The next coefficient row is D+reverse(D) pointwise.

Insert k copies of a p-cell word w at cut i and k copies of reverse(w) at L-i. Write j=L+g-i. For growth, moving the high insertion one place right is valid for every k whenever reverse(w)*a=a*u, a=Q[L-i], where u is the rotated high word at j; iterate the one-letter identity. For flat use u=reverse(w). If the actual incoming normalization carries at i and j are loops through w and u, all insertions normalize to the corresponding repeated emitted digit words. Since i+j=|D|, the digit inserts are mirror-aligned. The output tile is the sum of low emissions with the reversed high emissions. A cut may be relocated anywhere in a genuinely periodic interval by the same one-letter conjugacy identity.

Suppose an exact normalized stock cycle has transitions S_t(k)->S_(t+1)(k+delta_t), valid for nonnegative source/target counts, with genuine center, and every reference row contains a high coefficient and a coefficient outside {0,11}. If the fixed reference row length is L_t, then L_(t+1)=L_t+g_t-2*p*delta_t. A positive-length cycle implies 2*p*sum(delta)=sum(g)>=0. Choose a finite initial k at least the largest prefix deficit. Every lap is admissible, every phase nonBad under the original two Bad patterns, and the reserve does not decrease over laps. Realize the initial symmetric coefficient row by actual decimal digits, taking the first ordinary image as the positive seed. The original carry criterion proves all its iterates nonpalindromic. In fact zero gain is impossible for a genuine positive-length cycle, since repeating the full coefficient row repeats the next ordinary integer, contradicting strict growth. No such cycle has been found.

## Direct P53 center graph

For period T, growth flags G, true parity eps, and shift S=eps*G, an inward port is (l,h,z). Choose source q, low output A and outgoing u by divmod(q+l,10). Choose high incoming v binary, require B=q+v-10*h in 0..9. Flat emits A+B and target (u,v,-1); growth shift 0 emits A+z and target (u,v,B); growth shift 1 requires A=z, chooses w in 0..9, emits B+w and target (u,v,w). These are exact original ordinary column constraints in the actual center-aligned coordinate. An edge is a cyclic temporal q path, with all choices enumerated.

Terminal requires l=h in even phases. At odd phases q=2d, (h,C)=divmod(q+l,10). Flat odd gives next center 2C. Growth even gives next center 2z. Growth odd requires z=C and removes the center. The temporal parity returns because growth count is even. Start terminal propagation at an even-to-odd growth. This retains the true center.

For direct P53 at G=(1000)^6, L=(1,0,0,1,0,1,0,1,1,0,1,0)^2 and the corresponding Opp9 port, both parity graphs close at 19,608 states, no genuine terminal. This excludes any finite center cap for this particular direct 24-clock return (computed, not Lean checked). It does not exclude other architectures or temporal multiples. The union of open-block coefficient relations has 247 edges for even root and 178 for odd root. Each has a nontrivial SCC of 13 values {1,4,5,6,7,8,9,10,14,15,16,17,18}; hence a naive singleton-SCC lifting argument to temporal multiples fails. The next constructive target is a mixed-block return using the open temporal paths with nonidentical consecutive 24-blocks, not another bounded direct T24 cap scan.

## Scout summary

- Homogeneous run scout: 12,387 trials, 3,750,352 states, no normalized collision.
- Periodic interior scout: 53,978 trials, 6,479,945 states, no normalized collision.
- Six-tile exact quotient: 26,366 trials, 5,534,038 visited states, no cycle.
- Quotient controls: 49,187 edges; 236,620 expanded-row comparisons, including odd input and overflow; zero mismatches.
- Free-calendar temporal graphs T=2..13: no compatible stock cycle in explored domains; several graphs truncated. No global exclusion.
- Sampled mixed-block T48 beam: no terminal; not exhaustive.
- Local runtime lacks Lean 4.19.0, so no new theorem is labeled checked. Serotine registration refused for occupied agent slots.

## Standalone exact T24 graph replay

Run the following code as Python 3. It exhausts the graph and checks the recorded state hashes and open relation sizes. The code does not constitute a Lean proof.

```python
from functools import lru_cache
from collections import deque
from hashlib import sha256

G=(1,0,0,0)*6
L=(1,0,0,1,0,1,0,1,1,0,1,0)*2
HASH=('111170aba4dd9f401b5943d4729529fc2b69d6ec34c57296a0c47846b004bbae',
      '06e9a69898127e861f7d08c64bae246d0e22da3097e9b062e3efcbabb488995a')

@lru_cache(None)
def local(a,g,s):
    l,h,z=a
    out=[[] for _ in range(19)]
    for q in range(19):
        u,A=divmod(q+l,10)
        for v in (0,1):
            B=q+v-10*h
            if not 0<=B<10: continue
            if not g: out[q].append((A+B,(u,v,-1)))
            elif not s: out[q].append((A+z,(u,v,B)))
            elif A==z:
                out[q].extend((B+w,(u,v,w)) for w in range(10))
    return out

def successors(x,S):
    T=len(G)
    o=[local(x[t],G[t],S[t]) for t in range(T)]
    r=min(range(T),key=lambda t:sum(bool(v) for v in o[t]))
    o=o[r:]+o[:r]
    for root in range(19):
        if not o[0][root]: continue
        reach=[0]*(T+1); reach[T]=1<<root
        for t in range(T-1,-1,-1):
            mask=reach[t+1]
            reach[t]=sum(1<<q for q in range(19)
                         if any(mask>>k&1 for k,_ in o[t][q]))
        if not reach[0]>>root&1: continue
        path=[]
        def visit(t,q):
            if t==T:
                assert q==root
                yield tuple(path[-r:]+path[:-r] if r else path)
                return
            for k,y in o[t][q]:
                if reach[t+1]>>k&1:
                    path.append(y)
                    yield from visit(t+1,k)
                    path.pop()
        yield from visit(0,root)

def terminal(x,P):
    T=len(G); c=[None]*T
    r=next(t for t in range(T) if not P[t] and G[t])
    for j in range(T):
        t=(r+j)%T; l,h,z=x[t]; n=(t+1)%T
        if not P[t]:
            if l!=h:return False
            if G[t]:c[n]=2*z
        else:
            q=c[t]
            if q is None or not 0<=q<=18 or q%2:return False
            h1,C=divmod(q+l,10)
            if h!=h1:return False
            if G[t]:
                if z!=C:return False
            else:c[n]=2*C
    return True

for ep in (0,1):
    P=[ep];S=[]
    for g in G:
        S.append(P[-1]*g);P.append(P[-1]^g)
    S=tuple(S);P=P[:-1]
    root=tuple((l,1-l,(9*(1-l) if S[t] else 9*l) if G[t] else -1)
               for t,l in enumerate(L))
    seen={root};Q=deque([root]);union=[0]*19
    while Q:
        a=Q.popleft()
        assert not terminal(a,P)
        for b in successors(a,S):
            if b not in seen:seen.add(b);Q.append(b)
        reach=[1<<q for q in range(19)]
        for t in reversed(range(len(G))):
            nex=[]
            for oo in local(a[t],G[t],S[t]):
                z=0
                for k,_ in oo:z|=reach[k]
                nex.append(z)
            reach=nex
        for q in range(19):union[q]|=reach[q]
    digest=sha256(b''.join(bytes(v for l,h,z in a for v in (l,h,z+1))
                            for a in sorted(seen))).hexdigest()
    assert len(seen)==19608 and digest==HASH[ep]
    assert sum(x.bit_count() for x in union)==(247,178)[ep]
    trans=union[:]
    for k in range(19):
        for q in range(19):
            if trans[q]>>k&1:trans[q]|=trans[k]
    C={k for k in range(19) if k==1 or
       (trans[1]>>k&1 and trans[k]>>1&1)}
    assert C=={1,4,5,6,7,8,9,10,14,15,16,17,18}
    print(ep,len(seen),digest,sum(x.bit_count() for x in union),sorted(C))
```
