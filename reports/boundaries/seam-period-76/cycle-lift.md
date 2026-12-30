# N76CycleLift: the original 76-edge condition suffices

**Label: LEAN-VERIFIED.**

The strongest theorem uses an arbitrary family `Q : Nat → List Nat` in the existing `N76AssemblyMod11` construction. Its only physical premise is

```lean
∀ t, t < 76 → MovingWall.mwedgeOK 10 (N76AssemblyMod11.edge Q t) = true
```

From this premise, `all456_from_first76_variable` proves acceptance of every original edge for `t < 456`. The converse is immediate, so `first76_iff_all456_variable` gives an equivalence. Neither theorem assumes a seam width, a separate coefficient domain, an independently selected carry, a modular residue condition, or a junction equality. These endpoints are in [`VariableLift.lean`](../../../lean/P196/Boundaries/Seam76/CycleLift/VariableLift.lean).

Define `seed Q a k` by the existing raw moving-wall word at phase zero:

```lean
val 10 (N76AssemblyMod11.word (N76AssemblyMod11.pieces 0) (Q 0) a k)
```

For every `a,k ≥ 2`, the final physical endpoints prove

\[
\operatorname{orbit}_{10}(\operatorname{seed}(Q,a,k),456)
=\operatorname{seed}(Q,a+3,k+18)
\]

and

\[
0<\operatorname{seed}(Q,a,k),\qquad
\operatorname{Lychrel}_{10}(\operatorname{seed}(Q,a,k)).
\]

The existing `MovingWall` soundness theorem connects these conclusions to ordinary decimal reverse-and-add.

## The missing implication

The unknown seams are indexed modulo 76, while the literal backgrounds and trims depend on absolute phase. Repeating the seams six times alone does not establish the original output-word identities. The new implication proves complete acceptance across each shift by 76, retaining the original `pJL` and `pJR` values.

[`PhaseFacts.lean`](../../../lean/P196/Boundaries/Seam76/CycleLift/PhaseFacts.lean) proves the displacement change of ten, outer-band rotation by ten, inner-band rotation by two, and actual seam-inlet identities. The high inlet is independent of the binary low carry exiting the complete junction. [`Normalization.lean`](../../../lean/P196/Boundaries/Seam76/CycleLift/Normalization.lean) first proves that this actual exit is binary, then applies the inlet theorem. It retains distinct transient and steady reverse-U/reverse-V normalizations and derives the actual overflow flag from the existing public V3 background theorem.

[`Junction.lean`](../../../lean/P196/Boundaries/Seam76/CycleLift/Junction.lean) reuses those public non-junction checks while preserving the original unequal moving trims. Its remaining obligation is equality of the complete raw coefficient lists. No equality of integer values replaces this list equality.

## Exact cancellation without a width premise

Write `m = |U| + |left|` and `r = |right|`. The source output splits into a prefix of length `m`, the complete normalized seam window, and a suffix of length `r + 2`. The window retains one additional coefficient to account for the overflow-dependent one-place alignment.

The target splits at the same prefix length and an equal suffix length. Fixed border geometry proves that the subtraction defining `seamMove` is exact, that the movement is at most one, and that the target border lengths have the required balance. This covers the phases with zero right trim.

[`VariableWindow.lean`](../../../lean/P196/Boundaries/Seam76/CycleLift/VariableWindow.lean) requires only equal lengths for the two source normalization streams, which follows from `norm_length` for any finite seam, including an empty seam. It assumes no target-seam length. After equal prefixes are cancelled, equality of the remaining complete lists and equality of their suffix lengths determine the middle lengths. Exact append cancellation then yields the middle equality. The width-18 specialization is therefore unnecessary in the strongest theorem's hypotheses.

The remaining fixed-border comparisons are checked at every relevant literal phase and both binary port values. The 19 finite blocks cover exactly 456 geometry phases, 380 × 2 shifted-border cases, and 380 target-border cases. These tables enumerate known background data and bit ports; the unknown seams remain arbitrary lists. Low and high exit bits are supplied separately from their actual normalizations. [`BorderFacts.lean`](../../../lean/P196/Boundaries/Seam76/CycleLift/BorderFacts.lean) assembles the complete coverage.

## Complete original cycle

[`VariableAcceptance.lean`](../../../lean/P196/Boundaries/Seam76/CycleLift/VariableAcceptance.lean) proves exact acceptance equivalence between the original local edges at `t` and `t + 76`, for `t < 380`. It preserves both modulo-76 source and target indices explicitly, including the wrap from phase 75 to phase zero.

`VariableLift` derives every seam coefficient bound from the original first-76 acceptances, then applies the proved phase equivalence inductively to obtain all 456 acceptances. No coefficient bound is added as a final premise.

[`Assembly.lean`](../../../lean/P196/Boundaries/Seam76/CycleLift/Assembly.lean) proves the exact original full-cycle ledger:

| Quantity | Value |
|---|---:|
| Number of edges | 456 |
| `sumA` | 915 |
| `sumK` | 930 |
| `minA` | 2 |
| `minK` | 2 |
| Outer-counter gain | 3 |
| Inner-counter gain | 18 |

The literal backgrounds and modulo-76 seam index close at phase 456. Original `mwcycleOK` acceptance and the nonnegative gains then support indefinite repetition through the existing soundness theorem. This is an all-time implication.

## Verification scope

The root is `P196.Boundaries.Seam76.CycleLift.VariableLift`. Its exact import closure contains 32 new modules. The registry selects 49 semantic endpoints; all modules are subject to independent kernel replay. The closure retains the verified width-18 specialization because some general helpers are located there. The unrestricted final endpoint signatures contain no width hypothesis.

Private compilation and separate kernel replay passed for every source module under Lean 4.19.0, using at most 8 GiB, 1200 seconds, and one CPU per invocation. The selected endpoint axiom records contain only `propext`, `Classical.choice`, and `Quot.sound`. The unmodified official publication gate

```sh
python3 tools/verify.py --changed 0ff7bda56f708b2d48e0cd24aca3a1bc1a7482d5
```

passed the repository rules check,32 public-module builds,32 independent
kernel replays and 49 registered endpoint axiom audits. Gate duration was
286.099 seconds, with1024692 KiB peak child RSS. Each process retained one
CPU, an8 GiB address-space cap and a1200-second CPU limit; each checker
invocation also had a1200-second wall limit. Candidate source hashes matched
at the beginning and end. Independent full semantic and import-only packaging
reviews passed, including the unrestricted final endpoint signatures.

A preliminary monolithic fixed-table build was killed with signal9 after
199.88 seconds, with7395032 KiB peak RSS, before producing a proof object.
The identical finite statements were divided into19 smaller modules under
unchanged limits. Their complete coverage and successful kernel replays are
verified; the incomplete attempt is retained privately and is not counted
as a pass.

## Remaining obligation

The theorem constructs no accepted `Q`. Producing a family satisfying all first 76 original checker conditions remains necessary before this mechanism yields an actual decimal witness. Full N76 existence, the global decimal existence conjecture, and the orbit of 196 remain unresolved by this result. The finite phase tables do not decide those existence questions.
