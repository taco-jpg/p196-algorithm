# Nongrowing inverse ambiguity

Status: complete proposed Lean source, not yet compiled or accepted. P196 remains unresolved.

Write A=s.low, B=s.high, C=t.high and X for the input coefficient. Original Transition gives X<=18, C<=1, floor((X+C)/10)=B, and the complete identity t=nextState s X C. With s.overflow=0 and A<=1, the emission is

Y=(X+A) mod10 + (X+C) mod10.

For two transitions with equal Y, reduction modulo2 gives equal outgoing high bits C, since both are binary. Thus the only possible coefficient ambiguity comes from the different positions of the two normalization thresholds.

If A=C, both quotients are B and the emission is2X+2A-20B, which determines X. If A=1,C=0, the only threshold discrepancy is X=9. For B=0 the ordinary branch is2X+1 and the exceptional value at X=9 is9, coinciding only with X=4; B=1 has no discrepancy in the allowed input interval. If A=0,C=1, the discrepancy is again X=9; with B=1 it coincides only with X=14, while B=0 is injective. The two exceptional ports are therefore (A,B)=(1,0) and(0,1), with pairs4/9 and9/14 respectively. No unconditional determinism is asserted.

At output9 the exact regular solution is X=4+10B, C=1-A. The additional solution X=9 exists exactly when A+B=1, with C=B. Both inputs are positive even when the original State has started=false; all original Transition clauses remain in the iff statement.

For a complete nongrowing trace whose output sequence avoids9, induction preserves overflow0 and a binary low carry using the original nextState formula and input bound18. The one-column uniqueness theorem then identifies both inputs and every complete next State. The initial State must be the SAME in both traces. This theorem does not identify distinct ordinary orbits, assume a terminal centre, or claim any forbidden prefix is realized.

## Research role

The earlier6f866 post-boundary API supplied emptiness and interior existence. The new statements isolate exactly where branching can occur and preserve whole States, so an actual-history prefix argument can be deterministic between output9 columns. The separate arbitrary-depth ordinary-prefix exporter5332 supplies actual-history membership; this module does not repeat that bridge or any finite graph.

Only four supplied ambiguity controls were arithmetically checked. There was no classification census, graph enumeration, old path rerun, native compiler action or new accepted-ledger entry. Independent source review and all native verification actions remain outstanding.
