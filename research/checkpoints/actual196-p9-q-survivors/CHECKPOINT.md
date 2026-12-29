# P9 predecessor survivors

The module `P196.Direct196Nongrowth.PNineTenTenNineQSurvivors` is THREEPASS. Its accepted source, object, and expanded imported audit are frozen. Reuse them directly; do not rerun `run.py` on these accepted bytes.

## Verified result

The endpoint `canonical_p_nine_ten_ten_nine_q_survivors` has 14 explicit arguments. For a positive seed `n`, current time `t >= 3`, and canonical consecutive rows at times `t-1` and `t`, a current folded prefix `[9,10,10,9,z]`, `z` in `{7,8,9}`, has the original nongrowing predecessor alternatives or one of exactly two remaining growing predecessor forms:

- `[18,1,9,0,z]`;
- `[18,1,9,0,z+9]`.

The conclusion also retains current width at least 8, predecessor width at least 7, exact normalized width, the entire normalized output-column map, and the exact width in each terminal-carry mode. The new `GrowingSurvivorProfile` retains terminal carry 1, low carries `(1,0,0,0)` through positions 1 to 4, reflected carries `(0,0,0)` through positions 1 to 3, and the final low/reflected constraints associated with each tail. The last reflected carry has its bound and conditional constraint; it is not assigned one fixed value in every branch.

The same supplied canonical predecessor row is passed to `numeric_after_two_no_cut_prefix` at time `t-1`. Since `t >= 3`, this row has age at least two. The literal-prefix membership proof uses the accepted `growthRoots` and `growthRoot_mem_cutRoots`. It excludes `q 2 = 18`, leaving the two forms above. There is no extra finite-rank assumption in the public statement.

These are necessary candidates, not assertions that either candidate occurs in the orbit from 196 or that every local case is realizable. This module does not resolve P196.

## Verification and consumed work

Strict compile1 failed after 1.488337 seconds because the existing `DecimalZeroGap` namespace had not been opened for `backCarry`. The exact failed source and audit are preserved in `logs/compile1-source.lean.txt` and `logs/compile1-audit.lean.txt`; the error log and failed receipt remain available. The repair opened that namespace in source and audit and changed no proposition or proof argument.

Strict compile2 passed after 1.231025 seconds. Official same-object replay passed after 1.177356 seconds. The expanded imported audit passed after 0.985157 seconds. Both successful compile and audit report only `propext`, `Classical.choice`, and `Quot.sound`. The replay and audit left the object unchanged. Every stage used a 1200-second limit and an 8-GiB address-space limit. All commands, logs, timing, CPU, and cumulative child RSS records are in `RESULT.json` and `logs/`.

The ten accepted dependency source/object pairs were checked before and after execution. They were consumed through symlinks and remained unchanged. No accepted dependency was compiled or replayed. No inverse enumeration or rank computation was performed in this composition.

## Published-byte handoff

Parent `/root` handles GitHub and Serotine publication. Source blob: `6567c4a2e7a44c555e0f8ca68116eb2ee14adb57`. Object blob: `3c778c8aaa23c6acd557c85d49c10d7e675797da`. Expanded audit blob: `a64bb0aee5fb3176516eb36e837186dba11e652a`. The endpoint retains the nongrowing profile from the already accepted classifier without modification.
