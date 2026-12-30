# Same-orbit P9 growing Q grandparents

Status: THREEPASS. The source, object, and expanded imported audit are frozen. The first audit process was killed; the unchanged audit passed on an audit-only retry. Both attempts remain in the receipt. Do not rerun either runner on the accepted checkpoint.

## Verified statement

`P196.Direct196Nongrowth.P9GrowingQGrandparents.canonical_p9_growing_q_grandparents` has 18 explicit arguments. It accepts a positive seed `n`, time `t >= 3`, canonical rows `r`, `q`, `p` at exactly `t-2`, `t-1`, `t`, their widths `R`, `Q`, `P`, the existing current-width condition `P >= 5`, current folded prefix `[9,10,10,9,z]` for `z` in `{7,8,9}`, and actual terminal carry 1 for the incoming Q-to-P step.

Its conclusion preserves all of the following in one same-row statement:

- `P >= 8`, `Q >= 7`, and `R >= 7`;
- `R = Q` and `Q + 1 = P`;
- the exact normalized width and every output column of R-to-Q;
- the exact normalized width and every output column of Q-to-P;
- the complete accepted `GrowingSurvivorProfile` for Q;
- the actual tail identity `columnSum q Q 4 = z` or `columnSum q Q 4 = z+9`;
- the complete accepted `RProfile` whose final parameter is literally `columnSum q Q 4`.

There is no separate predecessor-edge hypothesis, assumed root membership, independently selected intermediate row, or independent tail parameter. The theorem does not assert that its antecedent occurs in the orbit from 196 and does not resolve P196.

## Composition proof

The accepted `canonical_p_nine_ten_ten_nine_q_survivors` is applied to the supplied Q and P rows. The actual incoming terminal carry excludes its nongrowing alternative. The retained Q profile supplies the first four folded columns `[18,1,9,0]`, while its actual fifth column is one of 7,8,9,16,17,18.

The identity `(t-1)-1 = t-2` transports the supplied canonical R row into the predecessor argument of the accepted `canonical_q_eighteen_one_nine_zero_r_parents` at time `t-1`. That theorem is applied to the same supplied Q row and its actual fifth column. The conclusion combines the two already established full transitions and width equalities without changing either profile.

## Verification

Strict compile passed in 2.016651 seconds. Official same-object replay passed in 0.771593 seconds. The first expanded audit ended with SIGKILL (`-9`) after 3.578632 seconds and emitted no Lean diagnostic. The unchanged audit then passed in 1.051875 seconds. The source was not recompiled and the official replay was not repeated.

The successful compile and imported audit report only `propext`, `Classical.choice`, and `Quot.sound`. The object hash remained unchanged throughout replay and both audit attempts. The imported audit expands both carry-profile predicates literally and applies all 18 arguments.

All twelve accepted dependency source/object pairs remain unchanged. No accepted dependency was compiled or replayed. No new inverse enumeration or rank computation was performed. The runtime identities, resource bounds, actual source/object hashes, all command records, output logs, and attempt results are preserved in `PLAN.json`, `RESULT.json`, and `logs/`.

Source blob: `0ccac0eb69dcf6265b572fa71842c9d395834282`.

Object blob: `2400abd80efe84857ae83a4ad582b7b86a5dfa86`.

Expanded audit blob: `35e95c4992bcb360aa41ff818029586970f03eda`.

Parent `/root` handles GitHub and Serotine publication. This endpoint is ready to consume from the accepted same-orbit frontier where the incoming Q growth premise has been established.
