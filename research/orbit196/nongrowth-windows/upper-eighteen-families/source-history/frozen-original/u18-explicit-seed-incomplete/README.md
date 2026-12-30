# Explicit decimal seed for the accepted U18 width family: incomplete extension

## Current verification status

This checkpoint preserves meaningful incomplete Lean work. The original first compile ended in a wall timeout after 210.33568289999675 seconds, emitted no object, and had an empty compiler log. The repaired source has **not been compiled**: the attempted dispatch was rejected before process creation when the selected execution environment changed. There was one native invocation, zero retries, and zero accepted-provider native calls.

The six proposed public statements and all definitions are unchanged between the original and repaired sources. The only repair is five replacements of `repeat first | split | omega` with `repeat first | omega | split`. Its effectiveness has not been established; no cause for the observed timeout is claimed.

Independent reviewer639 found no source specification defect and checked the exact digit interpretation and dependency contracts. That is a source review, not a Lean acceptance receipt. The target files use `.lean.in` names and are excluded from the active verified source tree.

## Intended mathematical statement

For every natural number n, define the explicit positive decimal integer whose high-to-low digits are

`1499`, followed by n+7 copies of digit `8`, followed by n+7 copies of digit `7`, followed by `5300`.

The source specifies that numeral through its units-index digit function, rather than through a separate string-formatting theorem. At n=0 the width is22. Its folded pairs are intended to be exactly

`[1,4,12,14] ++ replicate (n+7) 15`

with no center. The proposed extension directly instantiates the already accepted U18 family results: the SAME explicit seed would have its first palindrome at actual time15, the designated U18 row at time8 with width24+2*n, and all actual rows0 through14. The original six endpoints are `canonical_seed`, `seed_positive`, `represents_family`, `explicit_first_palindrome`, `explicit_eight_ancestor_row`, and `explicit_all_rows`.

The accepted family remains at commit [83253aed8121428330e64f6994061059e5a0f2fe](https://github.com/taco-jpg/p196-algorithm/commit/83253aed8121428330e64f6994061059e5a0f2fe), under `research/checkpoints/manager599-u18-unbounded-width-family`. Its source and emitted objects are not changed or rebuilt here. This explicit extension supplies no196 membership, modulo99 alignment, arbitrary-depth ancestry, all-time invariant, or P196 verdict.

## Preserved evidence

- `attempts/01/U18ExplicitSeed.lean.in`: exact original timed-out source.
- `attempts/01/TERMINAL_TRANSCRIPT.json`: preserved transcription of the actual completed `write_stdin` JSON result. This is **not** asserted to be byte-identical to the unavailable original on-disk receipt.
- `U18ExplicitSeed.lean.in`: exact five-priority-change repair, still source-only.
- `U18ExplicitSeedAudit.lean.in`: unchanged full six-contract audit source.
- `RECOVERY.json`: actual execution history, accepted base and unresolved obligations.
- `SPECIFICATION_REVIEW639.json`: independent source review, with native-pending status explicit.
- `MANIFEST.json`: original Git and SHA256 identities for each preserved body.

The original command and resource bounds are in the terminal transcript. Recovery requires the exact37 accepted donor provider objects and the already accepted `U18WidthData` and `U18WidthProof` objects. Compile only the repaired new module with pinned Lean4.19.0, then replay only its same emitted object using the pinned official checker, and run the unchanged full audit. Existing accepted modules must not be rebuilt or replayed as an assurance step.

## Publication scope

This is an additive research checkpoint on existing PR520, with exact-body readback and an expected-parent nonforce branch update. It is not canonical main integration or a claim that whole-repository catalog, reference, preservation, language, maintenance, or full-build gates ran in the unavailable original workspace. No toolchain, verifier, active Lean source or provider bytes are changed. Parent de389c878b53d590b9254ccc57f75921d8a35050 remains intact.
