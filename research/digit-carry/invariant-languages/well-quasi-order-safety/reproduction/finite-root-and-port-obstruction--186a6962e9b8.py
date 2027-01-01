#!/usr/bin/env python3
"""Finite-root and physical-port obstructions to the first-occurrence WQO.

This is an exact integer-arithmetic audit, NOT a Lean-checked existence
certificate. No claim is made that the entire upward bad basin is universal.

Notation: w is the list of sums of opposing decimal digits, from outside
inward; c is twice the true middle digit, or None. The first sum is positive.
For any realization of (w,c), reverse-and-add is the same integer:
sum_i w[i]*(10**i + 10**(L-1-i)), plus c*10**m if odd L.
Thus the canonical representative below gives the exact future regardless of
which physical realization is selected.

Let S be a safe forward-invariant downset for the #965 order (head H=2,
classes 0,9,11,1..8,10/12..18; true center fixed; sum mod9 fixed).
If w in S, retain the first H symbols and the first occurrence of each class.
Among the optional symbols retain a minimum-cardinality subsequence whose
sum equals their total mod9. At most 8 are needed: otherwise nine optional
retained symbols have ten prefix sums mod9, so a nonempty zero-sum block
can be discarded, contradicting minimality. Every deleted class was already
introduced in the retained prefix. The retained first occurrences number
at most four beyond H. Therefore any nonempty S contains a word with at
most 2+4+8=14 pairs, same true center. For h distinct classes in the head
and k classes in the whole word the sharper bound is H+k-h+8.
A minimal word has no nonempty zero-sum subsequence among optional symbols.

Exclusion rule: if a word's exact orbit reaches a palindrome, it is outside S.
If an exact orbit state has a legal compression that reaches a palindrome,
it is also outside S by forward invariance and downward closure. Likewise if
the compressed state is already excluded. This is a direct witness audit,
not a DFA/CEGAR implementation. The verifier below exhausts all physically
valid words of half-width 2,3,4. Observed exact counts:
m=2: 3066 direct, 696 compressed, 0 survivors.
m=3: 33593 direct, 37885 compressed, 0 survivors.
m=4: 245036 direct, 255902 compressed, 857144 to excluded smaller roots,
     0 survivors. The m=4 run was partitioned by first letter (1..17,18).
Consequently a nonempty S for THIS order would contain a word with 5..14
pairs (10..29 physical decimal digits); this is not a universal bound for
arbitrary Lychrel seeds or other orders.

Physical-port refinement: for fixed k>=1, record the genuine first k clocks
of a folded word, with true phase, center and excess terminal suffix for
each row. At each cut within the initial m columns, record the k exact
transducer ports, prefix sum mod9, position mod M, and first-occurrence
class masks in all k+1 rows. Decorate each column with its k+1 symbols and
the two adjacent cut tags. Fix first H decorated columns, boundary tags,
centers, growth flags and excess terminal suffixes as finite partitions.
Higman's lemma on the finite decorated alphabet gives a WQO in each
partition. A skipped interval between matched columns has equal endpoint
tags, hence is a loop in each physical transducer and changes neither
residue nor first-occurrence masks. The terminal excess suffix is retained.
Splicing the genuine local traces proves the compressed word's actual
first k transitions commute with deletion. This does NOT show all-time
monotonicity: comparison at the next clock would require the next unseen
trace. For i>=H each port has at most 40 values, the two modular tags have
9*M values, and the joint masks change at most 5*(k+1) times. Thus a repeated
cut is forced when m-H+1 exceeds 9*M*40**k*(5*(k+1)+1). This yields a finite
root bound for this refinement. No nonempty safe downset is established.

Concrete 196 exclusions: at clock 23 remove two repeated 9 symbols, giving
a quotient representative 99980108 which reaches a palindrome at clock 8.
Even retaining one exact physical clock, clock 67 admits deletion of
columns [3,11) (zero-based), q sum 108, equal flat ports (1,1), unchanged
center, and width residue modulo every divisor of 8. The compressed seed
65999999887674800 reaches a palindrome at clock 9. Clock 88 admits deletion
of [6,8), q sum 27, flat ports (1,1), preserves first-occurrence classes in
BOTH input and output rows, and width residue mod2. Its compressed seed
69997996899789898340001040002006301210 reaches a palindrome at clock 6.
The verifier checks these with original decimal arithmetic. These exclude
196 from the stated downset models, not from being an actual Lychrel.
"""
from functools import lru_cache
from itertools import product
from collections import Counter

def step(n):
    return n + int(str(n)[::-1])

def folded(n):
    s = list(map(int, str(n)))
    m = len(s)//2
    return tuple(s[i]+s[-i-1] for i in range(m)), 2*s[m] if len(s)%2 else None

def cls(q):
    return 0 if q == 0 else 1 if q == 9 else 2 if q == 11 else 3 if q < 9 else 4

def canonical(w,c):
    l = [min(q,9) for q in w]
    r = [q-x for q,x in zip(w,l)]
    return int(''.join(map(str,l+([] if c is None else [c//2])+r[::-1])))

def compress(w,H=2):
    keep = set(range(H))
    seen = set(map(cls,w[:H]))
    for i,q in enumerate(w[H:],H):
        if cls(q) not in seen:
            keep.add(i)
            seen.add(cls(q))
    opt = [i for i in range(H,len(w)) if i not in keep]
    dp = {0:()}
    for i in opt:
        nd = dp.copy()
        for r,z in dp.items():
            v = (r+w[i])%9
            zz = z+(i,)
            if v not in nd or len(zz)<len(nd[v]):
                nd[v] = zz
        dp = nd
    rr = sum(w[i] for i in opt)%9
    inds = tuple(sorted(keep|set(dp[rr])))
    return tuple(w[i] for i in inds),inds

def legal(w,inds):
    assert inds[:2] == (0,1)
    keep = set(inds)
    seen = set()
    for i,q in enumerate(w):
        if i in keep:
            seen.add(cls(q))
        elif cls(q) not in seen:
            return False
    return sum(w[i] for i in range(len(w)) if i not in keep)%9 == 0

def hit(n,T=100):
    for i in range(1,T+1):
        n = step(n)
        s = str(n)
        if s == s[::-1]:
            return i,n
    return None

@lru_cache(maxsize=200000)
def comp_hit(w,c,small):
    v,inds = compress(w)
    if len(v)<len(w):
        assert legal(w,inds)
        if len(v)<=small:
            return 'small'
        if hit(canonical(v,c)):
            return 'compress'
    return None

def exclude(n,small,T=150):
    for t in range(T):
        if t and str(n)==str(n)[::-1]:
            return 'hit'
        w,c = folded(n)
        if len(w)>=2:
            if len(w)<=small:
                return 'small'
            h = comp_hit(w,c,small)
            if h:
                return h
        n = step(n)
    return 'unknown'

def verify_width(m,small):
    counts = Counter()
    for a in range(1,19):
        for tail in product(range(19),repeat=m-1):
            for c in [None,*range(0,19,2)]:
                counts[exclude(canonical((a,*tail),c),small)] += 1
    return counts

def iterate(n,t):
    for _ in range(t):
        n = step(n)
    return n

def flat_port(n,i):
    s = list(map(int,str(n)))
    L = len(s)
    carry = [0]
    for j in range(L):
        carry.append((s[j]+s[-1-j]+carry[-1])//10)
    assert carry[-1] == 0
    return carry[i],carry[L-i]

def verify_examples():
    n = iterate(196,23)
    w,c = folded(n)
    inds = (0,1,3,5)
    assert w == (17,9,9,10,9,8) and c is None and legal(w,inds)
    assert canonical(tuple(w[i] for i in inds),c) == 99980108
    assert hit(99980108) == (8,357568865753)
    for t,i,j,m,expected,mod,allrows in [
        (67,3,11,65999999887674800,(9,89278888888888887298),8,False),
        (88,6,8,69997996899789898340001040002006301210,
         (6,8934873996675264992332994625766993784398),2,True)]:
        n = iterate(196,t)
        w,c = folded(n)
        v,d = folded(step(n))
        inds = tuple(range(i))+tuple(range(j,len(w)))
        assert legal(w,inds) and (j-i)%mod == 0
        assert flat_port(n,i) == flat_port(n,j) == (1,1)
        assert folded(m) == (w[:i]+w[j:],c)
        assert folded(step(m)) == (v[:i]+v[j:],d)
        if allrows:
            assert set(map(cls,v[i:j])) <= set(map(cls,v[:i]))
        assert hit(m) == expected

if __name__ == '__main__':
    verify_examples()
    assert verify_width(2,0) == Counter(hit=3066,compress=696)
    assert verify_width(3,0) == Counter(hit=33593,compress=37885)
    assert verify_width(4,3) == Counter(hit=245036,compress=255902,small=857144)
    print('All exact finite exclusions verified; no existence claim.')
