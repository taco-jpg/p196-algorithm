# An ordinary-image zero ancestor of N35

## Verified statement

There are positive integers `before` 和 `image`, with `image = Lychrel196.step before`, such that both canonical decimal words have width 71 和 paired column 1 equal to zero. Every term `before`, `step before`, `step (step before)`, 和 the third iterate is nonpalindromic 和 divisible by 99. The fourth iterate is exactly

$$N_{35}=11\cdot10^{35}(10^{37}-1).$$

Consequently `image` is a zero-column ordinary image whose third iterate is a regular target in the range s >= 27, while all three antecedents from `image` remain nonpalindromic multiples of 99. The theorem `not_image_backward_positive` refutes the corresponding universal backward-positivity assertion, including its ordinary-image premise.

## Exact orbit

| Iterate from `before` | Canonical width | Integer |
|---|---:|---|
| 0 | 71 | `90498999999999999999999999999999999990909090909090909090909090909501000` |
| 1 | 71 | `90509590909090909090909090909090909990909090909090909090909090909490409` |
| 2 | 72 | `180919081818181818181818181818181819981818181818181818181818181819080918` |
| 3 | 73 | `1000000000000000000000000000000000009899999999999999999999999999999999999` |
| 4 | 74 | `10999999999999999999999999999999999998900000000000000000000000000000000000` |

The outer paired columns are 9, 18, 9, 10, 和 1. Width increases on the last three steps. This example therefore belongs to the overflowing two-predecessor branch. It does not refute the narrower conditional third-predecessor positivity statement for the nongrowth Route branch, whose final outer columns are 5, 10, 和 1.

## Construction 和 relation to prior work

The source paired word is the symmetric word `H ++ [18] ++ H.reverse`, where

```
H = [9,0,4,10,8,14,18] ++ [9,18]^14.
```

Here exponent 14 means fourteen repetitions of the displayed two-entry list. Its canonical realization puts `max (q - 9) 0` in the lower member of each reflected digit pair 和 `min q 9` in the upper member; the central digit is 9. After one actual reverse-and-add step, the paired half is

```
[18,0,9,0,18,9,18] ++ [0,18]^14,
```

with centre 18 和 reflection. The generator `backward_image_zero_witness.py` calculates this one literal construction; it performs no ancestor enumeration. The Lean source independently certifies canonical digits, complete paired rows, actual arithmetic, 和 the logical counterexample through kernel proofs.

The earlier accepted `BackwardZeroWitness` module already established a nonpalindromic multiple-of-99 zero ancestor of N27. The present statement adds an actual nonpalindromic multiple-of-99 predecessor of the zero ancestor. This rules out repairing blanket backward positivity by merely requiring the source to be an ordinary image. Neither witness asserts reachability from 196, reachability from a regular-family starting value, or a resolution of P196.

## Lean source 和 endpoint map

Module: `P196.X07AdaptiveZeros.BackwardImageZeroWitness`.

- `X07AdaptiveZeros.BackwardImageZeroWitness.before_canonical`
- `X07AdaptiveZeros.BackwardImageZeroWitness.image_canonical`
- `X07AdaptiveZeros.BackwardImageZeroWitness.paired_rows`
- `X07AdaptiveZeros.BackwardImageZeroWitness.step_chain`
- `X07AdaptiveZeros.BackwardImageZeroWitness.four_steps`
- `X07AdaptiveZeros.BackwardImageZeroWitness.image_three_steps`
- `X07AdaptiveZeros.BackwardImageZeroWitness.zeros_before_and_after`
- `X07AdaptiveZeros.BackwardImageZeroWitness.all_four_antecedents`
- `X07AdaptiveZeros.BackwardImageZeroWitness.image_antecedents`
- `X07AdaptiveZeros.BackwardImageZeroWitness.not_image_backward_positive`

The source imports only `P196.Foundations.LychrelDigitSums`. It reuses the established `orbit_from_step` identity for the relation between the four-step 和 three-step formulations. The final endpoint retains positivity, canonical width, s >= 27, a positive landing time, nonpalindromicity, divisibility by 99, 和 the exact regular-target equation as explicit premises of the refuted universal statement.

## Verification evidence

Status: local compilation, fresh official `lean4checker` replay, 和 endpoint axiom audit all PASS. The receipt is `research/verification/P196_X07AdaptiveZeros_BackwardImageZeroWitness/attempt_0003/receipt.json`. The combined hosted intake remains pending; this local receipt is not a whole-repository gate.

- Source SHA256: `c1dfb75f25312acbc109c0480ac050701429171e0639ed6ecd9901149664fc8e`.
- Object SHA256: `169a2c0e7ae901e89195f37604ee4af2e102779f008508dc3d98744f2d8a98d0`.
- Receipt SHA256: `4b6d3484fefcf0e47938c65c96c01a845b71f2f7b4f5b9ef8cf667c463f002cb`.
- Generator SHA256: `4481ceadc1de3032cb8f36955e174179be6c41f94be230fe54504faa5af7e9fc`.
- All 10 requested endpoints were audited. Eight are axiom-free; `image_antecedents` 和 `not_image_backward_positive` depend only on `propext` 和 `Quot.sound`.
- Compilation took 8.528 seconds, fresh official replay 9.031 seconds, 和 the axiom audit 0.803 seconds.
- The source-rule scan passed 和 the recorded dependency sources/objects remained unchanged throughout the attempt.

Attempt 1 failed before elaboration because the restored environment lacked its Foundation object. The exact pinned dependency object was recovered from the accepted46 artifact. Attempt 2 reached Lean's default recursion-depth limit on the 71-digit certificate. Attempt 3 increased only `maxRecDepth` to 10000 和 passed; it did not change the mathematical statements or use an unchecked decision procedure. All failed receipts 和 source snapshots are retained alongside the passing receipt.
