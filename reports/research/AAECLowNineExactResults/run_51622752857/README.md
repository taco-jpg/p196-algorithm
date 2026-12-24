# Exact low-frame image of a nine

**Accepted:** both new endpoints compiled 和 passed the official Lean kernel replay in [run51622752857](https://github.com/taco-jpg/p196-algorithm/actions/runs/51622752857). Source commit: `e89786e1e969171260dab4dce83d1972cb9492e3`.

For an actual original low-frame edge whose source cells at j,j+1,j+2 are a,9,c with a,c≠9, the actual target coefficient is

`18 - 9 * (a / 10 + c / 10)`.

Thus two neighbors in0..8 force18; one neighbor in0..8 和 one in10..18 force9; two neighbors in10..18 force0. The target column is j for a moving frame 和 j+1 otherwise. The theorem retains full `Right228`, every scalar rotation, actual exterior carries, collars, crop, sufficient width, 和 the modulo228 closing edge.

The proof composes accepted `non_nine_carry_reset` 和 `accepted_aligned_pair`. The current result supplies two new endpoints. Its previously accepted carry-reset dependency was restored once from unchanged source, with all98 dependency pairs pinned. A separate postcheck required its exact original object hash before accepting the new leaf. The99 already available imports were untouched.

`TARGET_GATE_REPORT.json` is the exact7435-byte report recovered from its complete bounded export. `EXACT_RESTORATION_CONSOLE_RECORD.json` preserves the actual postcheck JSON console line; it is explicitly the console record, while the original saved postcheck file remains in the linked complete artifact. `INDEX.json` binds all identities, outcomes, timing, 和 object hashes.

P196 remains unresolved. This theorem strengthens the necessary transition constraints used in the cap search. The compact13-family Boolean encoding is a separate pending compilation.
