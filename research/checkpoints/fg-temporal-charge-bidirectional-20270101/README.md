# FG temporal charge and rotation-quotient bidirectional transfer

Intake main 4e255b30dd6ad663962c8ce7040d24594c448bbc, root README, docs/CURRENT_STATE.md, original Foundations/LychrelDigitSums.lean and lean/lean-toolchain (4.19.0), issue 506, terminal-scalar-front checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d, and complete-center-basin-stock-emitter-20270101 reviewed. No accepted decimal all-time proof found. Serotine status authenticated, new registration rejected AGENT_LIMIT; no other agent altered. Actual lean --version and lake --version each returned exit127.

## All-width temporal charge obstruction

Let a stationary head contain w folded pairs of an actual decimal word, at every clock. Write S_t for their coefficient sum; L_t is the actual low carry entering the inner side of the cut and H_t the actual high carry emerging from the inner side. On F (no overflow) set Q_t=0; on G Q_t is the high digit emitted at the innermost old head pair, which is omitted from the new head when the new leading 1 shifts pairing. Actual carries are in {0,1}. This argument works with any center and any head width w>=1 provided these are physical cuts.

Each low half addition has digit sum congruent to S_t-L_t modulo 9 (initial carry 0). High half addition has digit sum congruent to S_t+H_t-g_t, where g_t is the actual overflow. On G the head gains leading 1 and loses Q_t; on F neither changes. Thus
  S_(t+1) = 2 S_t + H_t - L_t - Q_t (mod 9).
For any T-clock stationary head return, d=gcd(2^T-1,9), necessarily
  C(A) = sum_{t=0}^{T-1} 2^(T-1-t)(H_t-L_t-Q_t) = 0 (mod d).
This excludes incompatible cuts at ALL spatial widths, without assuming fixed terminal extreme stock or spatially periodic internal tiles. For T divisible by 6, d=9. Equivalently C is conserved across any stationary-column transfer: subtract the two prefix recurrences for their difference q_t, and use q_T=q_0 modulo d. The exterior trace (0,g_t,g_t) has C=0. Temporal rotation permutes the summands with an invertible factor 2 modulo d, preserving the zero-charge class.

On the complete four-clock true-center basin's 58 distinct 24-clock candidate boundary traces, charges are 0:52, 3:3, 6:3. Six candidates (two rotation classes, each primitive period six) are excluded at arbitrary stationary-head width by this obstruction. The 52 remaining are ten classes up to FG-pair rotation. At T=8,16,32 all previously enumerated targets pass the corresponding gcd test. No claim that the other 52 are realizable.

## Exact bidirectional quotient

A stationary-column transfer is determined by a finite cyclic trace of triples (L,H,Q), Q=0 on F, together with q in 0..18 at the F phases. For adjacent inner cut use low outgoing and high incoming carries, plus actual high digit on G. The forward recurrence is given below. Its reverse is obtained by enumerating the same equalities in the opposite direction. This is exact as a local cyclic relation; physical full-head realization additionally requires connection to the true exterior and a true-center stock closure. FG-pair cyclic rotation commutes with the transfer relation, hence quotient reachability is equivalent to unquotiented reachability from the rotation-invariant exterior to the rotation-closed target set: lift each quotient edge by rotating its source representative to the actual preceding cut. This is an all-width reduction, not a bounded head-word enumeration.

The executed C++ bidirectional search without rotation, cap 1,000,000 per side, returned no hit: forward 208932 processed / 1004033 discovered / 1004032 arcs; reverse 7066 / 1000402 / 1000402. Rotation quotient without charge filter, cap 2,000,000 per side: 12 target classes; forward 769585 / 2000285 / 2063528; reverse 48729 / 2000356 / 2060754. With the charge filter: 10 target classes; forward 769585 / 2000285 / 2063528; reverse 51672 / 2000044 / 2039250. No hit before both caps. Counts can exceed cap when expanding a whole state. These are incomplete closures, not exclusions for the remaining ten classes. Actual physical integer verification: 18000 clocks, 440478 stationary-prefix charge checks, 129425 actual consecutive FG pair checks; true centers verified against independent direct decimal addition. 429 independently checked cyclic forward/reverse, rotation and charge comparisons. Lean not executed successfully; no kernel verification, complete existence certificate or infinite safety claimed.

## Reproduction (Python reference)

Generate target tuples from the complete center basin checkpoint's published terminal/backward/forward/targets functions (exact existing target generation, m=6 for T=24). The following implements the new theorem filter and reference exact quotient search. The C++ execution used the same forward recurrence with packed 96-bit traces and the prior checkpoint's reverse recurrence; the counts above describe C++, not a claimed run of this standalone reference.

```python
from math import gcd
from collections import deque, Counter

def charge(a):
    T=len(a); d=gcd(2**T-1,9)
    return sum(pow(2,T-1-t,d)*(H-L-Q) for t,(L,H,Q) in enumerate(a))%d

def canon(a):
    return min(a[k:]+a[:k] for k in range(0,len(a),2))

def forward(a):
    K=len(a)//2
    def rec(j,q0,q,p):
        if j==K:
            if q==q0: yield tuple(p),q0
            return
        L,H,_=a[2*j]; M,J,Q=a[2*j+1]
        lo,l=divmod(q+L,10)
        for h in (0,1):
            ho,v=divmod(q+h,10)
            if ho!=H: continue
            r=l+v; mo,d=divmod(r+M,10)
            for g in (0,1):
                go,w=divmod(r+g,10)
                if go==J:
                    yield from rec(j+1,q0,d+Q,p+[(lo,h,0),(mo,g,w)])
    for q in range(19): yield from rec(0,q,q,[])

def bidir(targets, reverse_col, cap=100000):
    T=len(next(iter(targets)))
    root=((0,0,0),(0,1,1))*(T//2)
    F={root}; R={canon(a) for a in targets if charge(a)==0}
    f=deque(F); r=deque(R)
    while (f and len(F)<cap) or (r and len(R)<cap):
        if F&R: return 'intersection',len(F),len(R)
        if f and len(F)<cap and (not r or len(R)>=cap or len(f)<=len(r)):
            a=f.popleft()
            for b,q in forward(a):
                b=canon(b)
                if b not in F: F.add(b); f.append(b)
        else:
            b=r.popleft()
            for a in reverse_col(b):
                a=canon(a)
                if a not in R: R.add(a); r.append(a)
    return ('intersection' if F&R else 'no hit before caps or closure',len(F),len(R))

# Prior complete-center-basin definitions targets(m), reverse_col(b)
# must be loaded before invoking this reproducibility check:
# tg=targets(6)
# assert Counter(charge(a) for a in tg)=={0:52,3:3,6:3}
# assert len({canon(a) for a in tg if charge(a)==0})==10
# print(bidir(tg,reverse_col))
```

Next target: exploit conserved charge together with additional independent physical boundary invariants or a variable-period emitter to eliminate the remaining growth of the two transfer frontiers; merely increasing the caps is not an all-time proof.
