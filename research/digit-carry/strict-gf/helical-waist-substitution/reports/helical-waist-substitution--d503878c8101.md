# Variable-length helical waist substitution and physical one-macro realization

Status: exact symbolic finite-family construction and necessary exterior obstruction; **not a Lychrel existence proof**. Source certificate blob: `9753d8df35586739eb197b7aaaa9af9bf636ca9d` (packets 0 and 4, zero-based). This is a substitution/causality argument, not the separate all-period head-intersection search.

## Exact original decimal arithmetic

Index mirrored digit pairs from the exterior inwards. Write q=a+b in 0..18; let u be the incoming low carry, v the outgoing high carry; U,V their respective carries at the next inward cut. At a growth (G) step let p be the pending output high digit from the preceding column, initially 1. At an F step p=0. The two physical output digits are l=(q+u)%10 and r=(q+V)%10 with U=floor((q+u)/10), v=floor((q+V)/10). The next pair sum is l+r for F, l+p for G; at G the next pending digit is r. Encode a cut by 20u+10v+p. Exterior cuts are 11 at G, 0 at F. True even center requires u=v; true odd center c requires floor((2c+u)/10)=v. These equations are the actual decimal digit addition, not a surrogate calendar.

## A free mixed-width grammar

Rows and cuts below are in G,F,G,F order; q4 is the row after four clocks. The five-component temporal cut consists of four packed ports and the previous phase-0 q. Explicit data:

A q:
  12 1 9 6 17 9
  3 4 10 15 14 8
  6 9 1 12 9 17
  14 15 10 4 3 8
A ports:
  30 22 1 9 17 38 30
  0 0 10 30 30 20 0
  27 6 9 12 33 30 27
  10 30 30 20 0 0 10

B q:
  12 1 18 13 9 11 17 9
  3 4 10 13 4 2 10 8
  6 9 1 7 9 5 0 17
  14 15 10 8 16 14 5 8
B ports:
  30 22 12 39 34 30 32 38 30
  0 0 10 30 20 0 10 20 0
  27 6 9 1 7 9 5 11 27
  10 30 30 20 10 30 20 0 10

W q:
  12 6 0 3 13 10
  3 9 6 3 7 5
  6 18 12 6 14 10
  14 15 12 9 11 6
W ports:
  30 22 6 0 14 34 31
  0 0 0 0 0 0 0
  27 17 39 22 17 35 20
  10 30 30 30 30 20 0

In all three q4 = [9] ++ q0[:-1]. Each A and B starts and ends at (30,0,27,10,9); W starts there and ends at (31,0,20,0,10). Thus any finite word U in {A,B} can be concatenated with W, preserving every local column equation. A and B have lengths 6 and 8, and row masses (54,54,54,54) and (90,54,54,90), respectively. Each contains an odd pair sum at each clock. An odd pair sum is a rigorous nonpalindrome witness. Substitution A <-> B preserves all five cut components and the mod-9 mass at all phases. In the co-moving frame the interior is an arbitrary word, not a required periodic repetition.

True center (even G start): cut31 has (u,v,p)=(1,1,1), giving odd center 1 after G. At F cut0, this doubles to 2, with carry0. At G cut20, (u,v,p)=(1,0,0), so center 2 gives a new pair 5 and no high carry. At F that extra pair has both ports0 and outputs q=10. Consequently at clock4 the center is again even, the right endpoint has advanced exactly one column, and the entire old body is restored one column inward if the incoming column is correct. This is a real center, not a cyclic closure.

## Physical one-macro family (no hypothetical exterior)

There is a useful exact physical near-splice. For every word U, take the even initial q list H ++ U ++ W, where H=[17,17,9]. Realize this by high digits min(q,9) and low digits q-min(q,9), reflecting the low sequence; the first digit is9. Direct exterior arithmetic gives these four rows on the first three columns and their right cuts:

| phase | q prefix | right cut |
|---|---|---|
| G |17,17,9|30|
| F |8,16,8|0|
| G |17,12,17|27|
| F |8,11,11|30|

The final port differs from the ideal temporal cut only in the low carry (1 instead of 0). At the first body column, phase-3 q=14 and the outgoing low carry is1 in either case. The extra incoming carry changes that column's output from9 to10, with no effect on any subsequent column or the true center. Hence for every U, **four original reverse-add steps** satisfy

    H ++ U ++ W  ->  [17,3,4,10] ++ U ++ W.

All intermediate widths and centers are genuine: even, odd with center1, odd with center2, even, even. All five states are nonpalindromic, by odd q in the displayed prefix or W (at phase1 use W). Example U=A gives the actual decimal seed 999919699960399140003080003088, with lengths 30,31,31,32,32. This proves a one-macro physical mixed-width growth identity for arbitrary words, not a renewal. In particular its new q1=3 cannot occur on an indefinitely strict GF trajectory (next section). No claim of all-time safety.

## Independently necessary exterior cycle

If an infinite genuine strict GF trajectory has at least two mirrored pairs, its G-start q0 must equal17. Indeed q0=9 forces the next G, not F; q0<9 cannot grow. For q0>=10, after GF, q0'=2(q0-9)+e, e in {0,1}. Values <=16 decrease until strict GF fails. Value18 cannot persist: F requires e=0, and q1' at the intermediate F row <=9 forces original q1 in {0,9}. After F, q1>=16, inconsistent with that requirement at the next GF. Thus q0=17 and e=1 indefinitely.

With at least three pairs, set a=q1,b=q2 at a G boundary, and let cg,cf be the incoming high carries from the suffix at the two clocks. The exact necessary prefix recurrence is

    v2=(b+cg)//10
    v1=(a+v2)//10
    x=(a+1)%10+7+v1
    y=(b+(a+1)//10)%10+(a+v2)%10
    w2=(y+cf)//10
    require (x+w2)//10==1
    a'=x%10+(x+w2)%10
    b'=(y+x//10)%10+(y+cf)%10.

The two unknown inward bits are allowed independently, so this is an overapproximation of all physical continuations, safe for a necessity result. On all 19^2 states there are 612 directed edges, one cyclic SCC, exactly the directed cycle

    (5,0)->(6,11)->(8,17)->(13,14)->(5,0).

There are 61 vertices reaching that cycle; the longest transient among them has 8 edges to cycle entry. Thus after at most 8 GF pairs (once q0=17 and three pairs exist), the first three G-start q's are forced to run through (17,5,0),(17,6,11),(17,8,17),(17,13,14). In particular the physical exterior has an eight-clock period on this prefix. At the four GF pairs the required F high carry at cut3 is respectively 0,0,1,1. This is only necessary, not sufficient for a physical infinite tail.

## Causality obstruction for bounded caps

Let a genuine infinite strict-GF orbit have a fixed exterior width h>=1 and exact helical transport at all four phases: the next macro's q at index i+1 equals the current macro's q at i for i>=h-1 (including the emitted last cap column), with the suffix containing at least one q !=9 in each phase. The latter is automatic in the mixed grammar above. For each phase j, let v_j be the inward high carry at cut h. The high carry at cut h+1 in the next macro is v_j, since the shifted suffix is identical and its first non-9 entry anchors the high carry independently of the center. Therefore the next macro's high carry at cut h is floor((q_{h-1}^{(j)}+v_j)/10). Starting from the phase-0 cap q word and four inward bits, compute all four cap rows uniquely using the physical exterior (u=0; high carry determined by G/F; initial G pending1) and backwards high carries, then compute the next macro state by these equations. This is a deterministic finite-state map with at most 19^h*16 states. Any infinite orbit under these hypotheses is eventually periodic in its cap and emitted columns. The mixed grammar permits arbitrary static spatial words, but a genuinely non-eventually-periodic emitter cannot arise from bounded cap plus exact rigid transport at every phase. Also, A/B substitutions cannot rewrite already transported columns in the co-moving frame.

A nonperiodic construction must consequently escape at least one hypothesis, e.g. grow the active cap, alter the transport at a moving seam, or use phase-dependent contact. This identifies precisely the missing renewal step rather than treating arbitrary concatenation as a proof.

## Reproducibility

The following pure Python verifier checks the finite prefix graph without external libraries. The local certificate equations above were independently checked for every column of A,B,W and the p3 continuation, including the physical center. The finite graph is an exact necessary prefix calculation, not a bounded search for a matching exterior.

```python
from itertools import product
V=set(product(range(19),repeat=2))
E={s:set() for s in V}
for a,b in V:
    for cg,cf in product(range(2),repeat=2):
        v2=(b+cg)//10
        v1=(a+v2)//10
        x=(a+1)%10+7+v1
        y=(b+(a+1)//10)%10+(a+v2)%10
        w2=(y+cf)//10
        if (x+w2)//10==1:
            E[a,b].add((x%10+(x+w2)%10,
                         (y+x//10)%10+(y+cf)%10))
assert sum(map(len,E.values()))==612
C=[(5,0),(6,11),(8,17),(13,14)]
assert all(E[s]&set(C)=={C[(i+1)%4]} for i,s in enumerate(C))
# Removing C leaves an acyclic graph: repeated sink removal.
D=V-set(C)
while D:
    sinks={s for s in D if not E[s]&D}
    assert sinks
    D-=sinks
# Exactly the set that can reach C, and worst transient length.
L=set(C)
while True:
    M=L|{s for s in V if E[s]&L}
    if M==L: break
    L=M
assert len(L)==61
D=L-set(C)
rounds=0
while D:
    D-={s for s in D if not E[s]&D}
    rounds+=1
assert rounds==8
```

Independent integer tests of the physical family confirmed the center and four-clock identity on mixed words. The arbitrary-word statement follows from the exact local equations, not from sampling. No Lean toolchain is available in this session; no Lean kernel verification or existence theorem is claimed. No changes to the original definitions. No new axioms.
