# N152 head/high carry couplings

## Result

The frozen actual high-triple domains give four affine equalities and two order inequalities for every width18 seam family whose original modulo152 edges are accepted at all phases below152. The original numerical coordinates retain the second-lap10-column shift.

| Phase | Actual numerical-name relation | Original variable indices |
|---:|---|---|
| 22 | `p_22_24 - 9 * b_22_24 = 6` | `396`, `5688` |
| 98 | `p_98_34 - 9 * b_98_34 = 6` | `1764`, `15588` |
| 30 | `p_30_25 - 9 * b_30_25 = 0` | `540`, `6730` |
| 106 | `p_106_35 - 9 * b_106_35 = 0` | `1908`, `16630` |
| 30 | `b_30_25 - 1 * b_30_26 <= 0` | `6730`, `6731` |
| 106 | `b_106_35 - 1 * b_106_36 <= 0` | `16630`, `16631` |

The `p` entries are raw pair coefficients in0..18. The `b` entries are actual reverse-normalization carries: `b_t_L` is the whole seam high exit, and `b_t_(L+1)` is the inward carry from the reversed remainder. These meanings come from the verified `CarryCoordinates` bridge; no independent carry is selected.

## Derivation and attribution

At the22-type cuts, the frozen triples are `(6,0,0)`, `(6,1,0)`, `(15,0,1)`, and `(15,1,1)`, ordered as `(head, inward high carry, whole seam high exit)`. Every existing option satisfies `head = 6 + 9 * exit`. At the30-type cuts, the options `(0,0,0)`, `(0,1,0)`, and `(9,1,1)` satisfy `head = 9 * exit` and `exit <= inward`.

The two private helpers project these consequences from `N152CarryCoordinates.high_triple_all_laps`. That theorem already handles both genuine N152 laps. No local arithmetic table, checker reduction, or76-phase transport is rederived. The underlying scalar result is attributed to the recovered three-module moving-cut artifact and its `N76MovingCutPorts` actual-checker integration; the coordinate/triple bridge is attributed to `N152CarryCoordinates`.

## Lean coverage

`first152_head_high` and `first152_high_order` give the natural-number relations. `first152_head_high_int` and `first152_high_order_int` prove the exact signed integer forms in the table. These statements have only width18 and actual original first152 acceptance as substantive premises.

`exported_head_high_names_eq` and `exported_high_order_names_eq` kernel-check the literal p/b names against phase and column records. `relation_table_sizes` proves the four/two row counts. The original/enriched variable indices are read-only metadata mappings checked against their unchanged common name prefix.

The named relations are statements about actual normalization readings. No arbitrary solver-valuation identity, numerical input change, query, compatible seam, decimal witness, or decision about196 is asserted.

## Verification

The frozen `HeadHighCouplings` module compiled on its first attempt and passed fresh official kernel replay with seven printed endpoints. The four semantic endpoints use only standard `propext` and `Quot.sound`; the three direct finite table/name checks are axiom-free.

Successful compilation/replay used9.876910 CPU-seconds; peak RSS was457580KiB. Each invocation used one pinned CPU,8GiB address space, and1200-second CPU/wall limits. Source-matched receipts and the exact six-row export are retained in `verification.json` and `coupling_rows.json`. Public relocation changes only the reviewed import path. The unchanged repository gate `python3 tools/verify.py --changed 1fe2170cd1f7cd5d284190bffae5f1cd1d38c1d8` passed: one module build, one fresh official kernel replay, seven endpoint axiom audits. The gate took64.234297 seconds wall,63.647223 seconds CPU, with474224KiB peak child RSS. Source and registry hashes remained unchanged.
