# Exact backward R16 adapter transducer and stationary-prefix obstruction
2027-01-01 UTC. Agent 1039. **Paper derivation and executed exact arithmetic, NOT Lean-kernel-verified, no all-time existence certificate.** Original decimal reverse-and-add unchanged. Source cap: research/checkpoints/p53-weighted-prefix-exclusion/cap16.py (611f5ab0c81d8197e7d699d2671a2c0882971232); original folded transducer: lean/P196/FoldedCarryTransducer/Definitions.lean.

## 1. Exact moving terminal

Let C_t=(q_t,c_t) be the 16 checked-in cap rows from cap16.py, with c=-1 for even or an even raw center sum otherwise. At phase t form the actual folded suffix

    J_t = reverse(q_t) ++ 9^m_t ++ q_(t+8 mod 16)
    center = c_(t+8 mod 16).

For M>=3, m_t=M at t mod 8=0, M-1 at 1..4, M-2 at 5..7. At G clocks 4 and 12, a new adapter cell is emitted to the left of the next J. Thus the adapter length increases by exactly two per 16 clocks and the true width by four decimal digits. At other clocks its length is unchanged. Every J_t contains an odd ordinary paired coefficient; each such physical integer is nonpalindromic, including any initial canonical digit split.

Exact admissible moving cut ports (l,h,d), with l incoming low, h outgoing high, d previous high digit at G, zero at F:

    0:  (0,1,1) or (1,1,0)
    1:  (0,0,0)
    2:  (0,0,0)
    3:  (0,0,0)
    4:  (l,1,d), l=0,1; 0<=d<=9; guard=7+l+d
    5:  (1,1,0)
    6:  (1,0,0)
    7:  (0,1,0)
    8:  (0,0,9) or (1,0,8)
    9:  (1,1,0)
    10: (1,1,0)
    11: (1,1,0)
    12: (l,0,d), l=0,1; 0<=d<=9; guard=1+l+d
    13: (0,0,0)
    14: (0,1,0)
    15: (1,0,0).

The right cap and reversed left cap each have a nonnine next to the stock; their categories are opposite. The carry bits across the stock are therefore opposite regardless of adapter low input. At the cut after its first nine, another nine is an exact full-port self-loop (including delayed high digit on G). Output insertion is inside the target stock, including the two growth cases and the two trimming cases. Induction on inserted nines proves the table independent of M>=3, not just a sampled width. The finite code separately checks M=3,4,7,20.

At the fixed original adapter cut, maintain an initially empty collar. The first emitted guard is kept in that collar after t=4; the second after t=12. Enumerate every possible incoming low bit and G delay at each clock, then require the entire true successor suffix and center exactly. The numbers of distinct collar words at t=0..16 are

    1,1,1,1,1,11,17,14,18,11,19,19,19,128,191,166,204.

There are exactly 15616 complete fixed-cut port histories, with 204 possible final guard pairs. Each history deterministically yields one guard pair.

## 2. Actual width-decreasing inverse map

At an ordinary column, let the right port be (L,b,D), where L is outgoing low, b incoming high, D outgoing high digit on growth (zero on flat). Given the target coefficient y, enumerate q in 0..18 and l in 0..1 with floor((q+l)/10)=L. Put u=(q+l)%10 and (h,v)=divmod(q+b,10). The exact reverse edge is:
* F: require D=0, y=u+v; predecessor coefficient q, left port (l,h,0).
* G: require v=D and 0<=y-u<=9; predecessor coefficient q, left port (l,h,y-u).

This is an iff with original Transition/emit (using its original -1 sentinel instead of zero in F). For F, parity of y additionally determines l from b; the only residue ambiguity for opposite l,b is y=9. For G, D and b determine q modulo 10; L bounds the carry-compatible representative. Recursing backward t=15..0 gives an exact reverse temporal column, with no projected carry choices. The source column symbol is q_0, target symbol q_16=y. Record positivity at all layers for the first ordinary column.

For a phase0 target adapter A of length n>=2, choose exactly the fixed-cut histories whose final emitted pair is A[-2:]. Remove that pair. Traverse the remaining n-2 columns from right to left with the above inverse column decoder. Require the final left history to equal the true exterior (0,g_t,g_t) at all 16 clocks and require first column positivity. If n=2, the empty source must itself match that exterior trace; none does. All ordinary columns plus the literal moving suffix and actual center are glued with the SAME boundary states. Forward/backward carry determinism gives the unique original integer reverse-add step at each clock. Hence accepted outputs are exactly the source adapters with the required real 16-clock image, reducing length by two; every actual predecessor appears. This is an exact partial relation, not a proof of cofinite coverage.

## 3. Concrete target filters

At phase0, the final source adapter coefficient q and low-out l satisfy d=(q+1)%10 and l+d=1. Thus q=0 or q=9 (the latter requires low input 1). At phase8 the analogous alternatives are 9 or18. A target at phase0 that is also valid for the next lap must have last-two guard pair (a,0), or (a,9) with a>=9 (if a=9, the preceding low bit must be 1). This reduces the 204 terminal pairs to 27 and the 15616 histories to 3204 necessary eligible histories.

For a cut at adapter length k define B=(-1)^k sum_{i<k}(-1)^i q_i mod 11. Ordinary carry telescoping gives B'=2B-l-h on F, B'=h-l-d on G without cut shift, and B'=-B_same-guard when a G appends one adapter cell. Using the above exact moving ports, the charge values at t=1..16 are

    0,0,0,0,3,4,7,2,2,2,2,2,10,9,6,0 (mod11).

These values do not depend on initial B or the chosen permitted growth delay. Every actual macro target has alternating adapter sum 0 mod11. At phase0 the suffix contributes 45+9M to the digit sum, at phase8 it contributes 36+9M, so S(A_8)=4 S(A_0) mod9 and S(A_16)=7 S(A_0) mod9.

## 4. All-width obstruction, not a fixed cap search

Construct the exact 16-layer ordinary-column graph from the true exterior ports, requiring q_16=q_0 at each scanned column and q_t>0 for the first column at all layers. No restriction on deeper tail or actual center is imposed in this head graph. All actual stationary prefix columns are covered. The C++ checker deduplicates pairs (destination state, input symbol), exhausts the reachable set, and checks every edge.

    First-column states: 16
    Reachable states: 13169
    Subsequent labeled edges: 13153
    Previously visited destination edges: 0
    Maximum prefix depth: 12
    One longest prefix: 10,4,6,14,0,18,12,14,4,8,6,3
    Intersection with the full 15616 fixed-cut R16 terminal histories: 0.

Since every subsequent labeled edge reaches a new vertex in the BFS forest, every reachable path has length at most 12. Thus no actual trajectory with GFFF repeated four times can have its first 13 paired coefficients unchanged across those 16 clocks (provided these are ordinary at every source clock). This is stronger than excluding a fixed cap length: it excludes every 16-clock append-only adapter, and every one-lap family preserving a sufficiently long prefix even with arbitrary nonstationary suffix recoding. The R16 terminal histories are disjoint even for the shorter unchanged-prefix cases. The entire adapter cannot return unchanged with only two guards appended, at ANY width. Empty adapter also fails.

This does not exclude a genuinely nonstationary prefix, longer temporal multiples, shifted periodic stock or alternative chronology. In particular do not claim R16 itself is impossible.

## 5. Consequences for inverse cover synthesis

Suppose C is a phase0 adapter language with C minus M(C) finite, where M is the exact partial physical macro. Each backward step decreases length by two. Every word in C can therefore be traced to one of the finitely many exceptions, and deterministic forward evolution yields at most one member of a given width per root. So |C intersect Sigma^n| is bounded by the number of exceptions, for every n. A broad language of independently choosable stock symbols with unbounded width-fibre counts CANNOT satisfy this cofinite cover; an actual candidate must select a slender sublanguage or use a distinct coalescence criterion. In particular a single repeating-stock class P W^k S is impossible for a one-lap cofinite cover: sufficiently large source and target share their first 13 coefficients, contradicting the exact head result. A finite union must have transitions between distinct limit prefixes, not just append two symbols to a fixed cap. No such nonstationary unbounded class was constructed.

## Reproduction and limits

    python3 inverse.py
    g++ -O3 -std=c++17 cyclic_prefix.cpp -o cyclic_prefix
    ./cyclic_prefix

Executed: 836 exact local forward/inverse edges; 9990 direct whole-integer folded steps; 64 full sixteen-layer inverse-column round trips; all terminal-history and forest counts above. No Lean 4.19 or lean4checker executable was available in the local runtime. No strict compile, kernel replay, or axioms audit is claimed. No accepted existence result. Original repo main unchanged. Next mathematical gate: find a slender nonstationary target family with actual width-decreasing closure, or exploit exact inverse selector to construct a genuine coalescent selection, not an independently chosen width or phase.
