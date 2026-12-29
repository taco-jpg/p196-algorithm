# Whole nongrowing [10,9,11] prefix inverse

The checked theorem `P196.Direct196Nongrowth.TenNineElevenFirstThreeInverse.raw_nongrowing_ten_nine_eleven_inverse` states that an admissible complete source whose actual nongrowing output begins [10,9,11] must itself begin [5,4,15]. It fixes the source's actual low carries at indices 1 through 3 to `001` and its reflected carries to `011`.

The statement assumes no fourth or fifth coefficient. It derives the needed source width from admissibility and the target prefix. The source function and width in the conclusion are exactly those supplied by the caller. The raw theorem retains an explicit terminal-carry-zero premise; the canonical consumer in `TenNineElevenPrefixExclusion` uses an established actual-orbit theorem to supply nongrowth.

## Files and verification

- `sources/P196/Direct196Nongrowth/TenNineElevenFirstThreeInverse.lean`: the source, Git blob `488594c20a1c5138cbcc4012246405627b87d597`.
- `Audit.lean`: the imported audit, with both prefix predicates and all carries expanded.
- `compile01.json`, `checker01.json`, and `audit01.json`: successful compilation, same-object replay, and imported-audit receipts.
- `STATEMENT_REVIEW.md` and `STATEMENT_REVIEW.json`: independent source-bound review, performed without repeated proof execution.
- `PROVIDERS.json`: the accepted foundation and prefix-obstruction dependencies. They were reused without recompilation or replay.

All three execution stages exited successfully, and the existing axiom output contains only `propext`, `Classical.choice`, and `Quot.sound`. The compiled object has SHA256 `3d745afbbe9e19095db53ec4fb20eda14f67dc67dde97d51e72209bbc6c17966`.

This result removes the old five-column restriction from the [10,9,11] inverse. Its role in the literal196 argument is to transfer that prefix to a predecessor with the already excluded [5,4,15] prefix. P196 remains unresolved.
