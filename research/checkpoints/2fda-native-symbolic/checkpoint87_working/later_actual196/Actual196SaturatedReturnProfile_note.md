# A genuine saturated-return segment on the ordinary 196 orbit

## Result and status

A new Lean source draft states a sufficient condition for safety of an actual finite segment of the decimal orbit of 196. The two witnesses are canonical digit representations of the actual numbers at times `k` and `k + P`. If their first three mirrored column sums agree and their widths satisfy

```text
2 * W = 2 * L + P,
```

then every actual time `k + t` with `0 < t <= P` is nonpalindromic.

The source is `P196.Actual196SaturatedReturnProfile`, current Git blob `9af47bcda0ea3198811f413c9f00822220586a14`, SHA256 `85467aef06c6ad34b29b1356c116f1df9d4a47fc9f315eb8c767eade6737b12d`, 7033 UTF8 bytes. It has two public endpoints and four private helpers. It is **source-only, independently unreviewed, and strict-pending**. No Lean, compiler, proof replay, orbit search, project query, hydrator, workflow, commit, or ref operation was invoked.

This does not prove that 196 has the assumed return. It does not produce complete left or right caps, an infinite sequence of returns, or all-time safety. The global accepted369 boundary and all frozen continuations remain unchanged.

## A duplication caught before publication

The eight-state profile was not a new target to solve. A fresh defining-module read found the complete existing proofs in [Agent2SaturatedProfile/Agent2SaturatedProfile.lean](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Agent2SaturatedProfile/Agent2SaturatedProfile.lean), blob `60be486789bdd7b8eaf45b9da4c54d4ad1182ab0`, SHA256 `7e8d1b73fcd6e0f1189d8f963bd1a1f272e6f0f0b45809fd89ea8b7ae3344d4c`.

That module already supplies:

- `saturatedEightCycleTarget`: equality in the global potential budget forces the exact eight-state prefix skeleton.
- `actualSaturatedEightCycleTarget`: the skeleton and constrained inner carries belong to the actual whole-word iterates.
- `numeric_saturated_prefix_profile`: ordinary numeric representatives at every intermediate time.
- `saturated_overflow_profile`: alternating overflow along the skeleton.

The initial working draft reproduced the first two arguments. It has been preserved only as superseded authoring history. The current source imports these results and makes no classification-novelty claim. The original module's historical authoring-status comment is retained as source history; this investigation did not establish a new completed execution record for it.

The prior [Saturated8CycleProfile](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Agent2SaturatedProfile/Saturated8CycleProfile.lean) also explicitly refutes a proposed sum-two law for the four odd-position inputs. The current source imposes no such law.

## What the current source adds

The first endpoint, `ordinary196_saturated_return_profile`, accepts independently supplied canonical witnesses at both actual times. Canonical width uniqueness and digit-value injectivity identify the endpoint with the endpoint produced by `iterPairs_representation`. The existing profile theorem can then be used without assuming equality of arbitrary infinite digit-function tails.

For each intermediate `i < P`, the conclusion supplies a canonical digit function `f` and width `V` for the actual number `Lychrel196.orbit 196 (k + i)`. Its prefix is `cycleState (r.val + i)`. The four constrained inputs are the actual carries

```lean
carry (columnSum f V) (V - 3)
```

at positions zero, two, four, and six of the eight-state clock. They are respectively one, zero, zero, and one. These inputs are not chosen independently of the canonical word. The exact `carry_congr_upto` theorem transfers them from the same iterated full coefficient word.

The second endpoint, `ordinary196_saturated_return_segment_safe`, derives safety of every successor through the endpoint. This safety hypothesis is not supplied by the caller. It is obtained from the classified prefix and the exact decimal palindrome-predecessor theorem.

The source does not assert safety at the starting time `k`. The given information controls the following step. When `P = 0`, the safety conclusion has no eligible `t` and is correctly vacuous.

## Why a classified prefix makes the next number safe

The existing eight-state skeleton is:

| Clock position | First three mirrored coefficients | A coefficient greater than 9 |
| --- | --- | --- |
| 0 | (8, 12, 9) | coefficient1 = 12 |
| 1 | (17, 5, 0) | coefficient0 = 17 |
| 2 | (8, 13, 5) | coefficient1 = 13 |
| 3 | (17, 6, 11) | coefficient0 = 17 |
| 4 | (8, 14, 8) | coefficient1 = 14 |
| 5 | (17, 8, 17) | coefficient0 = 17 |
| 6 | (8, 16, 16) | coefficient1 = 16 |
| 7 | (17, 13, 14) | coefficient0 = 17 |

Every outer coefficient is either8 or17, never11. Every row also has a coefficient above9 among its first two columns.

The exact [foundation theorem](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Foundations/LychrelDigitSums.lean) `DecimalDigits.step_palindrome_iff` says that a positive canonical number has a palindromic next step exactly when either all mirrored coefficients are at most9, or the outer coefficient is11 and every coefficient is0 or11. The skeleton excludes both alternatives. The eight scalar rows in the author audit check this arithmetic fact only; they do not evaluate any decimal orbit or Lean proof.

For `0 < t <= P`, the state at `k + (t - 1)` belongs to the skeleton. Its next ordinary state is exactly the state at `k + t`, by the original recursive orbit and `orbit_add`. This explains the inclusive endpoint and the strict exclusion of the starting time.

## How this bears on regenerative returns

This result replaces a per-step safety obligation for one saturated returned-prefix block by two genuine endpoint witnesses and an exact width equation. It is a concrete finite-block criterion on the original orbit. It does not replace the need to establish those witnesses.

An infinite regenerative proof would still need actual times linked on the same orbit, positive block lengths, and coverage of all later times. For this particular criterion, each block must satisfy the returned-prefix and exact half-width-growth premises. Neither the cap exclusions nor the finite-reserve construction establish such a sequence. The already formalized `LychrelCertificates.BlockCertificate.sound` supplies the generic composition logic; no duplicate wrapper around it is added here.

The distinction is mathematically significant. A three-column return records neither the complete center nor the two complete cap lists. The existing classification deliberately leaves four inner input bits per eight-step block unconstrained. It gives no full-word regeneration law and no guarantee that the next block uses the same physical interfaces. These are missing implications, not assumed counterexamples to every conceivable regenerative method.

## Existing results that constrain alternative regeneration ideas

Two similarly named saturation results concern different objects and must not be conflated:

1. [PaperSaturatedReturn.Returns](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/PaperSaturatedReturn/Returns.lean), blob `fe6794e888c9d51c4c5194e4d822ce24ccc012b3`, proves that no positive ordinary orbit has bounded-gap returns to a zero/nine saturated center with uniformly bounded end blocks. This obstructs that particular fixed-reserve regenerative scheme. It is not a statement about the eight-bulk right-cap class.
2. [PaperSaturated612.Main](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/PaperSaturated612/Main.lean), blob `02ca3cb8b7a375c14da75c0f47bda0aa84354435`, proves a strict clock inequality for checked6/12-family certificates. It cannot be silently used as evidence that a generic actual196 prefix return is saturated.
3. [Agent1PeriodicSaturation](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Agent1PeriodicPrefixSaturation/Agent1PeriodicSaturation.lean), blob `325c9e7f5fd0673f17fd2bdfb074dc41b4d5331b`, already transfers the prefix classification to complete quotient returns. Its source explicitly withholds an ordinary infinite-orbit lift.

These exact current-source reads prevent attributing prior results to this draft or proposing an already excluded fixed-center regeneration.

## The unresolved actual196-to-cap implication

The actual target remains the existing equivalence

```lean
DecimalDigits.conjecture196_iff_avoids_predecessors :
  Lychrel196.Decimal196Conjecture ↔
    ∀ k, ¬ DecimalDigits.PalindromePredecessor
      (Lychrel196.orbit 196 k)
```

The selected cap predicate `ReturningRightCaps` requires every original physical edge, including its final edge back to row zero. It does not follow from a three-column prefix return or a finite surviving history. A hypothetical palindrome of196 has not been shown to yield complete accepted caps at any period. Conversely, complete caps plus a gluing theorem still need an exact ordinary196 entry to become an actual196 proof.

The current source therefore contributes a rigorous finite segment criterion rather than a cap-extraction theorem. It provides no new accepted pair and does not change the outstanding entry, full-cap closure, or cofinal-return obligations.

## Verification boundary

The author audit contains43 explicit source/data checks, ten exact defining-source bindings, and eight scalar safety cases. The main source snapshot is `9efee64bcc5b7ff22183df860cf2d1847d2c70f4`. Existing APIs were read from that immutable snapshot. The source text and every published artifact are individually hashed and exact-readback after blob creation.

There was no compiler or proof execution, no raw-object audit, no active-project edit, no runtime activation, and no change to any accepted registry. Independent mathematical review and a fresh authorized strict gate remain required before admission.
