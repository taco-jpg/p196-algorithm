# Coupled b=1 continuation

Status: SOURCE_ONLY_UNCOMPILED. This source preserves the entire Task52 history and adds a conditional continuation on the SAME retained b=1 terminal. It does not infer an occurrence in orbit196.

## Exact rows and carries

The input is actual [10,4,15,5+2*e+9*c], with e,c binary. Task52's growing alternative requires b=0, so the SAME immediate predecessor is nongrowing. The next [5,2] row is nongrowing by the existing two-column helper. The [2,11,3] row is nongrowing by the existing small-third helper; no broader [11,18] proof is inserted.

| Row | Clock | Width | First four columns | Low carries | High carries |
|---|---|---|---|---|---|
| p | k-1 | W | [5,2,7,12+e+5*c] | [0,0,0,0,1] | [0,0,0,1,1-c] |
| q | k-2 | W | [2,11,3,6+2*c+e*c] | [0,0,1,0,0] | [0,1,0,0,(e+c)%2] |
| r | k-3 | W | [1,5,11,12+c+e*c] | [0,0,0,1,1] | [0,0,1,1,1-e*c] |
| s | k-4 | W-1 | [10,4,7+9*u,5+c+e*c+9*v] | [0,1,0,u,v] | [1,0,u,v,t] |

The actual Lean statement retains nested natural-number subtractions, every strict clock step, canonical witnesses, admissibility, exact nextWidth, full column joins, and all carry vectors. The table uses compact clocks only after those positive-clock facts.

The coefficient c+e*c takes values0,0,1,2 for (e,c)=(0,0),(1,0),(0,1),(1,1). The first two coefficient values coincide, but their q high-fourth carries differ. The original parameters therefore remain quantified separately in all formulas.

## High-second exclusion

The separate full actual theorem excludes [10,13,7+9*u,T] under u≤1,T≤16,T≠9. Growing input is excluded by the existing [10,13] helper. Three actual nongrowing predecessors have the following bounds:

- [5,6,13+5*u,U], with U+10*u≤17.
- [2,13,6+2*u,V], with 10*u≤V≤8+5*u.
- [1,6,13+u,Z], with Z≤3+3*u.

For u=0 the last bound contradicts the existing actual fourth≥7 theorem. For u=1 it contradicts fourth≥8. The lower bound10*u≤V is retained: dropping it would admit the NgCell y=9 wrap. The explicit T≠9 guard is also retained. The coupled returning fourth5+c+e*c+9*v satisfies the guards, so its SAME second-column bit is0.

## Width boundary

Task52 gives W≥8. At W=8, the first nongrowing predecessor's two descriptions of carry4 force c=0. The final growing predecessor then has width7 and fourth5+9*v; central parity forces v=1, hence fourth14. Its nongrowing predecessor would have an odd central fourth17-10*u, while its growing predecessor has fourth at most12. Both alternatives are impossible. Thus W≥9, and the retained new row has widthW-1≥8.

## Full-history attachment and residual scope

The entire9032-byte Task52 parent raw type is recovered by one exact4408-byte inverse insertion. Both original alternatives, the original e, all four earlier clocks, the original width-eight guard, and the already-proved b=0,c=1 return remain literal. The new b=1 continuation ends eight clocks below the original Task44 input and two widths below it.

The returned [10,4,7+9*u,5+c+e*c+9*v] family remains open. This is an exact lower-width obligation, not a claim of uniform same-family return. Root owns the complementary b=0,c=0 nongrowing continuation. V1's [4,13,11,1] and [2,6,15,10] work is disjoint.

## Evidence boundary

Thirty-four complete private declarations are literal copies from immutable Task44, Task52, Task36 and Task49 sources. Their custody is checked without replaying any donor suite. The new source uses explicit free-parameter cases, named carry equalities, and standard arithmetic proof terms. No scalar census, old author suite, Lean/native compilation, original, archive, opaque body, workflow or ref action has been executed for this continuation.
