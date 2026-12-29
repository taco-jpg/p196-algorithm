# First native verification: even-middle nongrowing transport

Author: researcher 433. Verification operator: researcher 531. This receipt records first native verification of an existing source, not a new mathematical authorship claim.

The exact author source `ce8916c3ca1f9b6fb6284d83b9083e41db61bf98` (3004 bytes) and supplied full-nine-argument audit `3c6c1205e5235f10c57f7cf7ef4f5edbedceb729` (673 bytes) passed unchanged. The historical `SOURCE_ONLY_UNCOMPILED` comment remains byte-identical; the successful native receipt supersedes that status annotation.

## Verified statement

Endpoint:

`P196.Direct196Nongrowth.EvenMiddleNongrowingTransport.same_even_middle_nongrowing_transfer`

For supplied coefficient functions `q,r`, width `R`, and index `j`, the hypotheses are:

- `Admissible R q`;
- `2 ≤ j`;
- `R = 2*j-2`;
- `carry q R = 0`;
- the full bounded same-row map `∀ i, i < R → nextColumns q R i = r i`.

The conclusion is exactly:

```lean
carry q j = carry q (j-1) ∧
  r (j-2) + 19 * carry q (j-1) =
    2 * q (j-2) + carry q (j-2)
```

All nine supplied arguments are applied in the separate imported audit. This is a conditional same-row center transport. It does not identify a center coefficient, force a carry value, establish a particular ancestry, or resolve P196. No N1122 investigation was performed.

## Verification receipt

| Stage | Exit | Elapsed seconds |
| --- | ---: | ---: |
| Strict Lean 4.19.0 compile | 0 | 1.590 |
| Official default-kernel checker replay of the identical target object | 0 | 1.137 |
| Exact supplied imported full-nine-argument statement and axiom audit | 0 | 0.421 |

Both compilation and audit report only `propext`, `Classical.choice`, and `Quot.sound` for the endpoint. The final source/audit contain no `sorry`, `admit`, `native_decide`, or axiom declarations. No source or audit repair was required and there were no failed attempts.

The only project dependency is the accepted `P196.Foundations.LychrelDigitSums` pair: source Git blob `8a865176625283648a8a20dd2411ed77670eb0a2`, object Git blob `63f80c5d3211e3835241337b7622593246519fb3`. The object was symlinked into the isolated object root. Both dependency identities were checked before and after execution. There were zero dependency compiler invocations and zero dependency checker replays.

Compilation and audit use `-j1 -DautoImplicit=false -DwarningAsError=true -DElab.async=false`. Each stage has an 8 GiB address-space limit, a 1200-second CPU limit, and a 1200-second wall limit. Exact command arguments, runtime identities, original stdout/stderr, and timings are preserved in `PLAN.json`, `RESULT.json`, the stage receipts, and `logs/`.

Accepted target object: 386048 bytes, Git blob `e0306c13a7a53755ad38844dc257aac4497fd4ed`, SHA-256 `8859de75d7f7dca4038753f8b4041d5e575f48bdf95cdc6f088f5723c6af9f6e`.

Source, audit, and target object are frozen. Parent researcher 531 handles publication and the existing claim `p196-531-even-middle-ce8916-first-native/f1`.
