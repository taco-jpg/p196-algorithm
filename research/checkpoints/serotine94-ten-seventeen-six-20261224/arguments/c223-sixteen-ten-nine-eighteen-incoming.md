# Exact incoming obstruction for [16,10,9,18]

The public full8 theorem assumes only an admissible source p of width at
least four and the four exact output coefficients 16,10,9,18. Its full8
PhysicalStep wrapper receives the same entire map and target prefix,
derives the source fit through accepted input_width_ge_four, derives the
target fit from nextWidth, and only then uses column three of that map.

## Mathematical proof

If the source grows, the accepted outer equation is
16 + 10 K = X + 1, with K = X/10 and X <= 18. For X < 10 it would give
X = 15, while for 10 <= X <= 18 it would give X = 25. Thus the source
does not grow.

The accepted public even_no_overflow_inverse is called at index0 with
half-output8, then at index1 with half-output5. These calls produce the
same source head8, second5, and zero low/reflected carry ports at both
cells. Their proofs are not copied or rerun.

At index2, write X=p2, H=carry p(L-3), K=carry p3. The exact inherited
equations are K=X/10, 0=(X+H)/10, and 9+10K=2X+H, with H<=1.
The zero high quotient gives X<=9 and K=0, so parity forces X=4,H=1.

At index3, write X=p3, H=carry p(L-4), K=carry p4. The equations now are
K=X/10, 1=(X+H)/10, and 18+10(K+1)=2X+H, with X<=18,H<=1.
If K=0, the quotient bounds force X=9,H=1, contradicting the output
equation. If K=1, that equation has left side38 and right side at most37.
Both modes are therefore impossible.

This proof excludes only the exact four-coefficient output. It does not
exclude the three-coefficient prefix [16,10,9] without its fourth premise.

## Reuse and source conservation

The first saved draft38afe had private scalar inversions for the first
two even output cells. Inspection of the existing public
DecimalPrefixObstruction.even_no_overflow_inverse identified a direct
accepted supplier. Selected R1 fb3d replaces those proof blocks by two
calls to its exact full10 interface and removes the unused setup.
Five recorded source operations invert completely. Both complete public
full8 types, the physical-wrapper body, imports, options, and full8+8
audit remain literal. Draft38afe remains historical and unselected.

The minimal closure has four project modules and four project edges:
the new source, PrefixObstruction, PhysicalTransport, and their shared
Foundation. Std is the sole external import. The three existing source
records and their historical-original qualifications are preserved.

The bounded reuse check inspected the complete56-source current actual
context, eight named/default code searches, the current owned Issue505
assignment, and the latest38 comments on pages13/14. No specialized
four-column supplier or competing owner was identified in that scope.
The accepted general even-cell inverse was found and reused. Unrelated
List-based head-sixteen results and old seven-column table snippets are
not used. No table evaluation, expanded census, or actual orbit
computation occurs.

## Intended SAME-history use

In the already retained growing oldest profile, c.high2=1 implies
c.high1=1 and c.high3=1, hence c begins [16,10,9,18]. Its actual older
admissible edge e->c therefore supplies this wrapper's exact premises.
The separate planned consumer will preserve the whole old profile and
all remaining growing siblings while deriving c.high2=0, c2=0, c.low3=0.
This implication is not silently inserted into an earlier source.

All new source, audit, and consumer declarations are SOURCE_ONLY_NOT_RUN.
Static text checks and mathematical source assessments do not claim Lean
elaboration or native acceptance. No original endpoint, opaque object,
ref, workflow, native job, or accepted-proof replay is used.
