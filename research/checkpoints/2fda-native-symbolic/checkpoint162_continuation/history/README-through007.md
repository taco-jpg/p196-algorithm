# Checkpoint162: exact actual-orbit restrictions and retained continuation

This publication freezes native evidence through attempt007. Decimal196 and the complete actual first-palindrome k1 obligation remain open. The accepted result table contains sixteen newly checked modules with75 public exports, plus one exact historical cache recovery with4 exports. Export counts include arithmetic helpers and history projections; they do not count independent exclusions.

## Main mathematical result

For every actual decimal196 orbit position, take a canonical digit map of width at least5. If the first four column sums are

`[10,13,6+j+9*u,8-j+9*r]`, with `j,u,r<2`,

then Lean proves `j=0`, `u=1`, and `r=1`. Seven of the eight parameter choices are excluded. The sole surviving column-sum prefix is `[10,13,15,17]`. These are column sums, not the decimal digits of the integer.

The proof retains the exact canonical digit maps, widths, times, complete column maps, transition modes and carry values along its earlier non-growing chain:

`[10,13,15,17] <- [5,6,17,18] <- [2,13,8,9] <- [1,6,14,9]`.

This does not exclude the entire band. It is a uniform necessary condition at every actual orbit position satisfying the displayed hypotheses. The accepted source is [Actual196BandP1EscapeRestriction](../../checkpoint162_native/attempt007/candidates/P196/Actual196BandP1EscapeRestriction.lean.txt); its full original result is [orbit-band-pone/result.json](../native-originals/attempt007/orbit-band-pone/result.json).

## Other accepted progress

The cap continuation preserves the earlier actual chain from `[10,5,0,9]` through `[5,2,10,9]`, `[2,11,4,9]`, and `[1,5,12,9]`, then a genuine growing predecessor in the family `[10,4+9*a,8+9*b,1+9*c]`. The remaining alternatives are retained.

The construction continuation refines the original SAME history with prefix `[10,14,6+9*b,9+9*c]`: the supplied complete carry record forces `b=0`. It retains the original `c` and the exact earlier non-growing row `[5,7,3,4+5*c]`, followed by a genuine growing predecessor `[14,2+9*u,1+9*v,3+5*c+9*r]`. The smaller predecessor width, full maps and carry values remain part of the returned history.

The earlier E-family result forces `p=z=1` for its actual family `[14,7+9*p,8+9*z,9*r]` under the original hypotheses, retaining the remaining `r` choice. The exact original construction histories are lifted through the checked restrictions rather than replaced with unconstrained local rows.

The finite certificate has a checked kernel bridge and three checked blocks, reaching orbit step1536. The supplied later band occurrences at steps17228/17229 and18586/18587 are diagnostic data. Their full finite certificate is still outside this acceptance table. In particular, the observed later band has a different reverse carry from the narrower original entry, so it is not a counterexample to that stronger history-qualified obligation.

All accepted modules, exact source/object identities, actual commands, public theorem names and stage timings appear in [native-acceptance.json](../native-acceptance.json).

## Exact verification boundary

Each accepted pair passed strict Lean4.19.0 compilation with warnings treated as errors, official kernel replay of the unchanged compiled object, and an imported type/axiom audit of every declared public theorem. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. Inputs and output identities were checked before and after. Accepted provider proofs were not rebuilt or replayed in later batches.

The historical Ports cache recovery is explicitly separate from new mathematics. Failed sources, original compiler messages, blocked target receipts and failed metadata preparations are retained byte-for-byte. A failed compiler run can print error-recovery axioms; no such run is accepted as a proof.

## Archived material and live continuation

The archive includes all289 original UTF-8 members from attempts001 through007,107 unique author artifacts with complete input/output contracts and reproductions, and the exact frozen native tree. Accepted binary objects have public gzip/base64 transports with full original binary identities. Original workflow ZIPs are also retained in the user's Library; their IDs and digests are recorded in [original-artifacts.json](../original-artifacts.json).

[author-artifacts/INDEX.json](../author-artifacts/INDEX.json) maps every author snapshot to its original labels and full byte identities. Historical source-only labels are preserved. Native acceptance is established only by the separate original checked results.

Attempt008 was activated at commit `7c2359301f8ffa83581be6d8cdee315c022340a9` with seventeen candidate modules and102 public exports, reusing183 accepted provider pairs. It covers the repaired cap restriction, narrower fifth-column correlations, p1 terminal histories, construction SAME-U restrictions, and finite blocks004 through008. Its results are deliberately outside this frozen through007 acceptance table and will be recorded by the continuing run.

The single existing owned branch is retained for continuous research. Publication uses the seven unchanged whole-repository gates; it neither changes the mathematical definitions nor adds a canonical registry admission. The paused scheduler remains paused.
