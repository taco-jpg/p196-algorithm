# Accepted Fourth-only coefficient/pair supplement — inactive

The exact Fourth mathematical package is accepted on main `ea9e7f0847c2bcb7d2a96fc129c85890b084a721`. Source `ce08abdc8fb38df160bf546bd282d8dcaf24864a` reuses all 15 exact accepted source/object keys from `cf919770128ead79475e4d0338d8d035ab9d7f07`, whose gate performed 15 fresh official replays and 23 endpoint audits. The compact three-array export matches every saved stage, projected pair and removed pair exactly.

The actual-row Lean endpoints are `W20ScalarT240.caps_fourth_domains` and `W20ScalarT240.caps_fourth_projected_pairs`. Their premises retain the original `capsB 23 rows=true`, every actual row `t<240`, and the discharged bound `4<=23`. Clock phase does not identify rows twelve steps apart.

## Payload

`fourth-unary-pairs-extra.cnf` contains 1,240 clauses and no auxiliary variables. Its 45,729 bytes have SHA256 `79dae1c8c995cccbfb1a27b18471dc7f25268f27d9575816037560d0550891ef`.

The first 240 clause bodies are byte-identical to the prior inactive pair supplement. The following 1,000 clauses exclude individual coefficient values from the accepted Fourth projections: 920 at original column 19, 80 at column 20, and none at column 21. Column 18 is untouched. Original SAT IDs remain unchanged; the maximum used ID is 24,227, below the original maximum 306,606.

The source consumes the saved root `fourth_support` masks from `d9510a58`. It does not recompute support unions or graph transitions. It verifies containment of all 561 accepted final Fourth states in those masks, then uses the original `blocker_clause` and constant-normalization helper.

## Verification evidence

The existing export binder passed against verification SHA256 `d6f3d5d4601de6e5d73430963e183190ad87936f1d00830ce44526242e45168c` and raw export `02086e79d83b60a40a76bd8c112c2d1f3793e22dfcf0d3aca9f714f170a4ff1d`. Its exact receipt is `FOURTH_EXPORT_BINDING.json` in the archive and the sibling export-binding checkpoint. The current and original receipts' 15 source/object keys were independently compared and matched.

New coefficient controls exhaustively checked 18,920 Boolean assignments to the actual signed/constant bit vectors. Of these, 7,160 satisfy the original coefficient domains; exactly 1,000 are forbidden, with zero mismatches. The prior 138,880 pair-control assignments are reused through their pinned receipt, without rerunning them.

Executed source SHA256: `f06ce4c843251841c8330eb3a52c04dfc45518013962be607b3caafd4415695a`. Full receipt SHA256: `139d57875b4c328c7cb81b5c2812051de361438b4fea7bd21047a006a42faa16`. The archive retains the complete source, payload, receipt, binding and per-file manifest.

## Continuation boundary

This file is prepared and accepted-export-bound, but inactive. The sole constructor owns any later activation at a safe paused epoch and must preserve the current base, completed-frontier blockers and checked learned additions. This lane did not modify them.

The stronger Fifth restriction packages remain separate. No solver speed, nonredundancy, cap witness, exclusion, or P196 verdict is asserted.
