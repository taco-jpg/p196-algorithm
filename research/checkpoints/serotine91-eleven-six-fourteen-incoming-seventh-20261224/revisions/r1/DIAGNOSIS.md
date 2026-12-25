# IncomingSeventh R1: three explicit carry splits

## Original outcome

The original candidate `07419947d7b1cc4a03ef7399a2078e02be76dfc7` failed its first compile at carrier `2b24fa8ea97603bfb2bc2fad9f647e83d2978c9c`, run `51815605585`, job `160190446332`. Compile exited 1 after 13.652547551999987 seconds. It did not reach replay or the imported audit. The original source, log, receipt, publication metadata, failed results, and intake ledger remain byte-exact in `original_failure/`.

There are four reported errors at three proof sites. The two errors on line 155 are the two existing `hf4` branches. Each diagnostic retains an unresolved carry variable whose bound is already 0 or 1. R1 adds only a zero/nonzero `by_cases` at each of these three sites; the nonzero branch is 1 by the existing upper bound.

| Original site | Unresolved carry | Existing bound | R1 change |
| --- | --- | --- | --- |
| 147:35, `a5Fourteen` | `carry a 6` | `aLow6Bound` | Split zero/nonzero before `omega` |
| 155:35, branch `f 4 = 8` | `carry f 6` | `fLow6Bound` | Split zero/nonzero inside the existing head branch |
| 155:35, branch `f 4 = 17` | `carry f 6` | `fLow6Bound` | Same split inside the other existing head branch |
| 178:41, `hout` | `carry a 7` | `aLow7Bound` | Split zero/nonzero before `omega` |

## Why the existing hypotheses suffice

### `a5Fourteen`

Write `x = a 5`, `p = output a 5`, `alpha = carry a 6`, `beta = carry a (A-5)`, and `gamma = carry a (A-6)`. The existing proved facts give

```
p + beta = 6
x + 1 = p + 10 * alpha
beta = (x + gamma) / 10
7 <= x
alpha <= 1, beta <= 1, gamma <= 1
```

If `alpha = 0`, the first two equations imply `x <= 5`, contradicting `7 <= x`. If `alpha = 1`, then `p >= 5` implies `x >= 14`; therefore the reflected equation forces `beta = 1`, and the two linear equations give `x = 14`. R1 makes precisely this `alpha` split explicit. The later existing `aLow6One` and `aBack5One` declarations are untouched.

### Both `f5Cases` branches

Write `x = f 5`, `alpha = carry f 6`, `beta = carry f (F-5)`, and `gamma = carry f (F-6)`. In the `f 4 = 8` branch, the already-bounded cuts imply both `carry f 5 = 0` and `carry f (F-4) = 0`. In the `f 4 = 17` branch both are 1. Combining the existing growth and column equations with `a 5 = 14` gives the same reduced identity in both branches:

```
x + beta = 6 + 10 * alpha
beta = (x + gamma) / 10
alpha <= 1, beta <= 1, gamma <= 1
```

For `alpha = 0`, `x <= 6`, hence `beta = 0`, and `x = 6`. For `alpha = 1`, `15 <= x <= 16`, hence `beta = 1`, and `x = 15`. These are the original two disjuncts. R1 only exposes the `alpha` split inside each existing `hf4` branch.

### Output bound in the large `a 6` branch

At the final failing site, the existing `a6Upper`, `hsmall`, and `hnine` facts give `10 <= a 6 <= 16`. The already-proved `aLow6One` and the column equation give

```
output a 6 + 10 * carry a 7 = a 6 + 1
output a 6 <= 9
carry a 7 <= 1
```

If `carry a 7 = 0`, the output would be at least 11, contradicting its digit bound. Otherwise the carry is 1, so the output is `a 6 - 9 <= 7`. R1 exposes this final carry split and leaves the subsequent proof of `e 6 <= 13` unchanged.

## Preservation and review boundary

The exact three reverse substitutions reproduce every original source byte. All three public signatures, the entire two actual-orbit wrapper bodies, the sole accepted import, the full intended audit, and endpoint metadata are unchanged. Static regeneration reproduces all 3142 audit bytes from the repaired source's signatures. No premise, theorem conclusion, table, width bound, canonical row, or carry equation was added or weakened.

This is a source repair awaiting independent root review. No Lean compiler, kernel checker, native gate, inverse query, orbit evaluation, or ref mutation was run. The original failed compilation remains unaccepted; no success is inferred for R1.
