# Complete incoming cover for actual [10,2,7+9b]

Status: source-only, uncompiled. P196 remains UNDECIDED.

The prior guarded chain required b=1 or the fourth column<=2. This source retains both incoming modes without that premise. Every predecessor remains canonical at its exact clock, with the complete pointwise join and correlated low/high carries.

## Nongrowing mode

The original SAME-width chain remains [10,2,7+9b] <- NG [5,1,3+5b] <- NG [2,10,11+2b], for b<=1. The two predecessor clocks and complete carry vectors are retained. All17 inherited private declarations are literal from current repaired guarded source75aa; no inherited result is counted as new.

## Growing mode

The outer emission forces predecessor head9, low carry1=0 and high carry1=1. The second-column emission and reflected carry transition force second12 and high carry2=1. Hence the third-column emission forces b=0 and third13, with low carry3=1. The incoming prefix is exactly [9,12,13], low[0,0,1,1], high[1,1,1,v], v<=1. The fourth emission is (p3+1)%10+(13+v)%10, hence at least3.

Widths4 and5 are excluded respectively by reflection of second/third and parity of the center13. At width6 the shared carry gives v=1 and reflection gives p3=13, fixing the supplied row's fourth column to8. The actual predecessor clock bound yields current k>=6; its width is exactly W-1.

## Guarded corollary and failed shortcut

The second endpoint preserves the prior1531-byte raw public type. Its nongrowing alternative is returned unchanged. Its growing alternative contradicts b=1 or fourth<=2. The complete main endpoint has no guard and preserves the live growing branch.

An attempted forward-invariant absence shortcut was rejected on ordinary source inspection: A124W3Data000 contains key10349, the code of [9,12,13]. That textual observation is not an independent Lean lookup proof and does not imply actual orbit occurrence.

## Verification and continuation

Current author checks60/0 verify literal donor bodies and complete interfaces. A single fresh two-cell diagnostic checked114 scalar assignments,3 eligible assignments,0 counterexamples. It is not a proof certificate. Actual compilation, official same-object kernel replay and full imported-type/axiom audit remain pending. The two direct dependencies are already accepted and must remain import-only. This source is outside the frozen six-module retry.
