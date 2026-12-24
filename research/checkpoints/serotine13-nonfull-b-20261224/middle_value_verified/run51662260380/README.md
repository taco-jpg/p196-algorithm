# Exact values and zero-boundary middle: accepted subresults

Original run: https://github.com/taco-jpg/p196-algorithm/actions/runs/51662260380
Original source commit: `647967ad8ad10ddb6d415e3f2d96103f3941818a`.
Original aggregate outcome is **FAILED** at the final, unaccepted `BMiddleActual` parser error. This checkpoint accepts only the two earlier modules whose strict compile, same-object official checker replay, and separate imported public-endpoint audit actually passed.

| Module | Public theorem audits | Compile / replay / imported audit | Object SHA-256 |
|---|---:|---|---|
| `P196Research13.BDeltaOneExactValue` | 7 | 0 / 0 / 0 | `6d75a6f3e530b812a4f575b39c90c2d93352dc4b7d859a641fc4efb6a3249dcd` |
| `P196Research13.BMiddleProjection` | 2 | 0 / 0 / 0 | `9a1d84cc92588a7a4218f506d5a184f858eadec9170225e6bee605a1166ffc13` |

## Mathematical content

`actual196_delta_one_full_words` retains the original canonical ordinary196 predecessor, its full nonoverflow successor join, and both complete coefficient words. For arbitrary natural `m` and `t>0`, the hypotheses are a canonical current width `2*m+9`, B target prefix `ZeroGapB.target m 11`, current overflow carry one, and a palindromic next ordinary196 iterate. The complete predecessor word is `ZeroGapB.source m ++ [0] ++ ZeroGapB.source m`; the current word is `ZeroGapB.target m 11 ++ [0] ++ ZeroGapB.target m 11`.

Under the same hypotheses, `actual196_delta_one_values` proves

```
orbit 196 t = (66 * 10^(m+2) + 55) * (10^(m+5) + 1)
orbit 196 (t+1) = 121 * (10^(m+2) + 1) * (10^(m+5) + 1).
```

No restriction `m>=4` or first-hit premise is added. These are conditional exact family identities, not a claim that such an iterate exists, or a proof of P196.

`BMiddleProjection.zero_boundary_middle` restricts a full coefficient transition to its original padded middle when both shell boundary carries vanish. It retains zero middle carry, unchanged padded middle width, and equality of every middle output coefficient. `same_middle_column_sum` identifies those original middle input coefficients with the column sums of the actual sliced digit function. It does not assert that the padded middle is canonical. The actual196 wrapper remains unaccepted in this checkpoint.

## Verification evidence

The complete original artifact `artifact17798782439.zip` is unchanged: 2,570,857 bytes, SHA-256 `b5526d0c7cfdc9827a10ddceaaf761a891e7f1901a50ff15b26b1f85f2705b0f`. It contains all original source, native-stage logs, runtime provenance, dependency metadata, accepted objects, and the final failure. Selected originals are also readable directly beside this file. `accepted_subresults.json` records the actual commands, UTC times, process IDs, resource limits, source/object identities, all nine public endpoints and their axiom sets. The review script verified every regular archive member against extraction and starts no native proof process.

All accepted axioms are among `propext`, `Classical.choice`, `Quot.sound`. The exact compiler and unchanged official checker hashes are retained in the original receipt. The accepted FullWord object was reused from run51658255092 with zero repeated proof stages. The 78 accepted P196 imports were restored from their exact original A6/Gate12 evidence. This is not a whole-project acceptance or P196 resolution.

The final failure is preserved verbatim: `BMiddleActual.lean:69:67: unexpected identifier; expected '}'`, followed by missing structure fields. No BMiddleActual object is accepted. Its proof-local record-layout repair and final selective verification will be a separate checkpoint.
