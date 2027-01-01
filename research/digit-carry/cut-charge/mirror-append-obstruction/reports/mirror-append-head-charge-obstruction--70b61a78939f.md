# Even growth-shadow mirror append: head–charge obstruction and cap-edit law

2026-12-31 Pacific. **PAPER PROOF + exact finite arithmetic checker; not a Lean kernel receipt; no Lychrel witness.** Independent of the paired regular recognizer/compiler. The obstruction even ignores the intermediate palindrome guards, so it applies to the guarded version as well.

## Physical source and scope

Use original reverse-and-add. At an even-width pre-growth checkpoint let X be the exterior-to-center list of shadow pairs (a_i,b_i)=(q_i-9H_i,q_i-9L_(i+1)), where q_i is the sum of the actual mirrored digits, L_0=0, H_0=1, L_m=H_m at the true even terminal. Carry equations are L_(i+1)=floor((q_i+L_i)/10), H_i=floor((q_i+H_(i+1))/10). The alphabet is the ten diagonal pairs (d,d), d=0..9, and (0,9),(9,0). Let phi swap pair coordinates. This is the arithmetic quotient used in GrowthEpochAdjacentDomain (blob e67cb0a80fd759298c3482a82b9f6bcdae752c90); see also GrowthSourceOutputCoherence (7b6406512541f7ef889286ace2575ee7bcefd60d) and GrowthEpochVertical (fb5b50e9f110f053747ad2d7fccac189eff4b359). A macro starts at an even growth source and ends at the next even growth source, hence performs exactly two G clocks and all intervening F clocks, with no third G. We exclude repeated exact X_next = map(phi,reverse(X)) ++ [d], not arbitrary other quotients or arbitrary cap edits.

At an asymmetric label the two ports are necessarily both (0,1) for (0,9), or both (1,0) for (9,0): substitute q=9 into the two carry equations. Therefore the last label of an even word is diagonal, since L_m=H_m. At the actual head a diagonal label is (d,d) with d>0: if q_0=9, L_1=0 and the label is instead (0,9); if q_0>=10, L_1=1 and d=q_0-9. Since a terminal appended label becomes the next head, each d_t on a continuing mirror-append chain is a positive diagonal. In particular asymmetry cannot be newly introduced by these terminal appends.

## Exact charge and cap-delay reduction

Let s_t=sum_i(a_i+b_i) mod 9. This equals the residue of the next original integer n+rev(n), because the q entries give its unnormalized full decimal polynomial, and subtracting nine times a carry preserves the residue. On a macro of T_t clocks, s_(t+1)=2^T_t s_t mod 9. Reflection and phi preserve charge, so the fresh positive diagonal digit is UNIQUELY
    D(s,r) = the member of {1,...,9} congruent to 5(r-s) mod 9,
    d_t = D(s_t,s_(t+1)).
No assumption about a fixed duration or fixed terminal symbol is made.

Two mirror-append macros give X_(t+2)=[phi(d_t)] ++ X_t ++ [d_(t+1)]. Thus for t>=4 the first, second and last digits at macro t are respectively
    a = D(s_(t-2),s_(t-1)),
    c = D(s_(t-4),s_(t-3)),
    b = D(s_(t-1),s_t).
The required next head digit is b. This uses actual endpoints, not an independent head/center guess.

## Head-only necessary transition

Write delta_i=(b_i-a_i)/9. The ordinary growth emission is q'_0=b_0+delta_0 and q'_i=b_i+a_(i-1)+delta_i-delta_(i-1) for i>0, by substituting the original carries in u_i+v_(i-1) (at head the lag is 1). In particular if the first two source shadow digits are diagonal a,c>0, immediately after the first G the physical head and second pair are a and a+c. The incoming high carry to the first pair is forced 0 if a+c<9, forced 1 if a+c>9, and either bit is allowed if a+c=9.

For any positive leading pair q and incoming high carry h in {0,1}, G is ready iff q+h>=10; otherwise F changes q to 2q+h. G changes q to (q mod 10)+1. These are exact physical head equations. At every later step relax h to either bit; a genuine physical macro is necessarily among the paths of this relaxation. Let E(q) list the pairs (number of F clocks, next G-ready leading pair), branching only on the two h possibilities. It is a well-founded recursion since q increases strictly on each F and q>=10 is G-ready. After the first G use the forced/ambiguous carry above, then take the second G and another E. Retain an endpoint q>=10 with diagonal digit q-9. This defines a small arithmetic set H(a,c) of (T,next head digit). It does not construct or traverse any paired regular graph, quotient compiler, spatial relation, or Bad recognizer.

A necessary edge on a five-residue history (p,q,r,u,s) is therefore
    (p,q,r,u,s) -> (q,r,u,s,2^T*s mod 9)
where (T,D(u,s)) belongs to H(D(r,u),D(p,q)).
All five residues lie in a single doubling orbit: {0}, {3,6}, or {1,2,4,5,7,8}. The following self-contained integer checker evaluates the recursion and a finite path-length induction. S_k consists exactly of histories admitting k edges in the relaxation. Empty S_k excludes even an arbitrary nonperiodic clock path.

```python
from itertools import product
from functools import lru_cache

@lru_cache(None)
def E(q):
    R=set()
    for h in (0,1):
        if q+h>=10: R.add((0,q))
        else: R.update((t+1,b) for t,b in E(2*q+h))
    return R

@lru_cache(None)
def H(a,c):
    R=set()
    hs=(0,) if a+c<9 else (1,) if a+c>9 else (0,1)
    for h in hs:
        first={(0,a)} if a+h>=10 else {(t+1,b) for t,b in E(2*a+h)}
        for t,b in first:
            for u,x in E(b%10+1):
                if x>=10: R.add((2+t+u,x-9))
    return R

def D(s,r): return (5*(r-s))%9 or 9

expected=[[1,0],[32,9,2,0],[7776,3690,1913,838,389,119,60,35,0]]
for j,C in enumerate(((0,),(3,6),(1,2,4,5,7,8))):
    A=set(product(C,repeat=5))
    edges={}
    for p,q,r,u,s in A:
        edges[p,q,r,u,s]={(q,r,u,s,s*pow(2,T,9)%9)
                         for T,b in H(D(r,u),D(p,q)) if b==D(u,s)}
    counts=[len(A)]
    while A:
        B={x for x in A if edges[x]&A}
        assert len(B)<len(A)
        A=B
        counts.append(len(A))
    assert counts==expected[j]
    print(C,counts)
```

Executed counts: 1 -> 0; 32 -> 9 -> 2 -> 0; 7776 -> 3690 -> 1913 -> 838 -> 389 -> 119 -> 60 -> 35 -> 0. Initial distinct edges respectively 0, 9, 4590. The last class has no path of eight macro edges once the four-history cap formula applies. In particular twelve successive pure mirror-append macros from any even growth shadow are impossible: use the eight edges starting at t=4; each digit used on those edges is positive because the corresponding next head actually exists. This excludes an infinite seed in this pure format, including all time-varying macro choices and all seed widths. It is NOT a general decimal Lychrel exclusion. Independent regression: 3470 deterministic random genuine integer even growth sources with diagonal first two and diagonal target head passed the H and charge checks (10000 20-digit initial draws, RNG seed 196); the proof is the exact arithmetic relaxation, not this finite orbit sampling.

## Broader role swap / variable split

Retain an arbitrary core Y, and allow *replacement* of both caps rather than moving every old label unchanged:
    X=A ++ Y ++ B,
    X_next=P ++ map(phi,reverse(Y)) ++ S,
    |P|+|S|=|A|+|B|+1.
Here P,S may depend on phase and on the genuine two-growth clock. Write chi(W)=sum of both digits of its shadow labels. The exact signed charge equation is
    chi(P)+chi(S)-chi(A)-chi(B)=(2^T-1)*s mod 9.
The head equation above applies to the actual first two labels of A and first label of P, not to D of delayed residues. Thus the cap edits break exactly the hypothesis producing the five-residue contradiction. For an insertion inside the reversed core, add its charge to the left side and count its length in the width equation; unlike a terminal append it may be an asymmetric label (charge zero mod9). The even terminal must still be diagonal, and the initial port must still be (0,1).

A further exact true-center constraint for long homogeneous diagonal terminal stocks: if the source has a sufficiently long suffix (y,y)^k with 1<=y<=9, immediately after its first G the true odd center and terminal ordinary coefficients are 2y. Subsequent clocks on the homogeneous center halo act by q -> 2(q-9*floor(q/10)), with even q in 2..18; this includes even-to-odd and odd-to-even births since the emitted low/high digits coincide in that halo. At most one column at each boundary is lost per clock since every even coefficient is nonnine. For k>T+2 the final even growth-source terminal shadow digit is the positive representative of 2^T*y mod9. This is an actual terminal restriction on scalar cap exchanges, not permission to independently prescribe a terminal digit.

The open constructive task is to realize a changing cap edit with the signed charge, physical head, true terminal and full ordinary synchronization, and to prove preservation of nonpalindromicity on EVERY intermediate clock. The equations above are necessary, not sufficient. No candidate passing the full original relation, no seed, no existence claim. Lean 4.19 is unavailable in this runtime; the private workspace refused registration at AGENT_LIMIT. No changed definitions, axioms, placeholders or branches were introduced.
