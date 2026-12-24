# N76EarlyResetEntryLimit
Original phase4 acceptance into `A++[s,11,0,2]` forces `s≤11` for every width.
The original full window retains discarded5 and the exact tail rows `[11,0,2,5]`.
Those rows force source tail `[1,9,10,1]` or `[1,9,10,10]`.
The preceding actual low contribution is at most2; the actual high contribution is at most9.
Therefore targets ending `[s,11,0,2]` with `s≥12` have no original phase4 predecessor.
In particular, `[3,4,11,9,3,10]++W++[10,10,0,13,11,0,2]` has no such predecessor for any `W`.
All source bounds and carries come from original acceptance; no hidden width or nonempty-prefix premise is used.
The frozen general phase4 window is reused through `N76EarlyAncestry`; no parent source is duplicated.
Lean: two modules, five endpoints, four first-attempt build/replay successes, no failed module attempts.
Only `propext` and `Quot.sound`; no solver call, sharpness/converse, or ordinary196 claim.
Independent source review PASS: `d3c9f7c6e31b89ba07089132257c1189489ff86fd2eead6cc36969b506a9e372`.
Two import relocations only; proof bodies and namespaces are unchanged.
Original changed gate passed:2 builds/2 fresh official replays/5 audits,62.210447seconds,715060KiB.
