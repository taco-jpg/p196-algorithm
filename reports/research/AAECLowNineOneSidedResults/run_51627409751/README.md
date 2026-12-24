# Accepted two-cell low-nine rule

## Mathematical result

Let an actual low edge of `Right228 R rotation` have adjacent source
coefficients `a,9`, with `a != 9`. If `y` is the aligned target coefficient,
the new theorem proves

`y + 9*(a/10) = 9 or y + 9*(a/10) = 18`.

Consequently, a left neighbour in0..8 gives `y in {9,18}`; a left neighbour
in10..18 gives `y in {0,9}`. The right tail is unrestricted and can be empty.
The theorem retains the actual carries, both collars, the original crop,
arbitrary scalar rotation, and the227-to0 edge. It requires only `j+2`
free cells at each phase, so width17 has16 eligible windows.

The target is free column `j` in a moving frame and `j+1` in a stationary
frame. The five existing neighbour cubes yield five guarded Boolean clauses.
For low-class cubes the target literal is `bit0 OR bit1`; for high-class
cubes it is `NOT bit1`. Combined with the earlier image-set and neighbour
parity facts, this basis recovers the exact two-neighbour image when both
neighbours differ from nine.

The previous thirteen-pair preparation was superseded before execution.
It is preserved as history, not reported as a failed proof.

## Actual verification

The native run is [51627409751](https://github.com/taco-jpg/p196-algorithm/actions/runs/51627409751),
job159578041164, at commit
[c0f71d1cc5dfcc9e1347a190a6e4eaf1908a9cfc](https://github.com/taco-jpg/p196-algorithm/commit/c0f71d1cc5dfcc9e1347a190a6e4eaf1908a9cfc).

Both new modules passed strict compilation and official same-object kernel
replay. Their five printed endpoints use only the standard axioms recorded
in the raw report. All106 accepted imports remained unchanged; there were
zero baseline rebuilds. The old b658 encoding was restored to its exact
previous c6f755 object, then verified by the mandatory separate postcheck.
That restoration is not counted as new mathematics.

`ACCEPTANCE.json` records all source/object/receipt/artifact identities.
`TARGET_GATE_REPORT.json` is the exact10945-byte raw native report.
`EXACT_RESTORATION_CONSOLE_RECORD.json` is the exact observed stdout JSON;
the original indented postcheck file remains in artifact17784593021.
`JOB_LOG.txt` is the retained actual job log.

## Scope

No cap, First228 witness, decimal Lychrel witness, or seed196 proof is claimed.
The independent full physical RIGHT17 search continues from saved state.
The optional Python clause provider remains source preparation; expected
clause counts must not be reported as an actually emitted model.
