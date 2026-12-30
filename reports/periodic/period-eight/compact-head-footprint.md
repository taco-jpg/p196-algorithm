# Conditional head constraints for original compact returns

**Three original Lean modules are accepted, covering five public endpoints.** Their exact sources, complete imported type/axiom audits, original stage receipts, object identities, plus Root admission records are preserved in [CP53](https://github.com/taco-jpg/p196-algorithm/commit/191130343d5684683e38ef449c02b689266813c5). Canonical active-main module integration is **NOT_PERFORMED**. P196 remains open; no positive decimal Lychrel witness is supplied.

The [publication manifest](../../../research/checkpoints/rec0-rotation/compact-head-footprint-acceptance.json) binds the exact source environment without copying provider trees or changing registered module names.

## Exact selected sources

| Module | Accepted source | Complete imported audit | Original native run |
| --- | --- | --- | --- |
| CompactHeadFootprint | [104b6f68](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted14/sources/CompactHeadFootprint.lean) | [Full type/axiom audit](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted14/audits/CompactHeadFootprintFullTypeAudit01.lean) | [52816078433](https://github.com/taco-jpg/p196-algorithm/actions/runs/52816078433) |
| CompactPeriodicHeadFootprint | [077e4026](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted15/sources/CompactPeriodicHeadFootprint.lean) | [Full type/axiom audit](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted15/audits/CompactPeriodicHeadFootprintFullTypeAudit01.lean) | [52823549790](https://github.com/taco-jpg/p196-algorithm/actions/runs/52823549790) |
| CompactReturnHeadPropagation | [c936ef34](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted15/sources/CompactReturnHeadPropagation.lean) | [Full type/axiom audit](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted15/audits/CompactReturnHeadPropagationFullTypeAudit01.lean) | [52823549790](https://github.com/taco-jpg/p196-algorithm/actions/runs/52823549790) |

Each selected module passed original strict compilation, official replay of the same emitted object, then its complete imported type/axiom audit. These are nine original stage passes. Observed endpoint axioms are subsets of `propext`, `Classical.choice`, `Quot.sound`. Accepted providers were copied without compilation or replay.

## Mathematical scope

The objects are the coefficient lists produced by the original `Rec0Rotation.compactRun`. The donor-head footprint endpoints assume an initial `Bounded C`, symmetry `C.reverse = C`, plus `4 ≤ C.length`. The separate local three-step endpoint has its own assumptions listed below.

- `CompactHeadFootprint.compact_nondeleting_three_step` retains arbitrary cut `u`, an actual time divisible by four, the positive intermediate width, plus the original cumulative compatibility flag. It gives the exact three successor-head equations with their actual bounded incoming carries.
- `CompactHeadFootprint.compact_zero_head_footprint` uses the original flag at time 81. Every head at time below 80 equals the original donor head, except for the explicitly allowed alternatives in the table.
- `CompactPeriodicHeadFootprint.compact_zero_block_head_footprint` gives the corresponding head constraints in block `j` from the actual cumulative flag at `80*j+81`.
- `CompactPeriodicHeadFootprint.compact_zero_all_time_head_footprint` retains the hypothesis `∀ N, (compactRun 0 C N).2 = true`. Its conclusion covers every actual compact time.
- `CompactReturnHeadPropagation.six_return_head_footprint` assumes the original flag at 480 plus an actual return `(compactRun 0 C (80*k)).1 = C` for some `1 ≤ k ≤ 6`. It constrains every head below 480. Divisibility `k ∣ 6` or a separate equality at time 480 is not an added premise.

| Time within an 80-step block | Allowed exceptional head |
| --- | --- |
| 25 | 6 |
| 26 | 12 |
| 27 | 9 |
| 45 | 9 |

These alternatives are disjunctive necessary constraints. They are not assertions that an exception occurs. A complete compatible returning core still has to be constructed. The conditional all-time statement does not establish its all-time flag hypothesis.

## Original verification authority

[Root registry34](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted14/terminal01/RootAcceptedRegistry34.json) admits Footprint104b from original run 52816078433. The later Periodic source in that same run failed; its failure remains separate from the accepted Footprint object.

[Root registry36](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted15/terminal01/RootAcceptedRegistry36.json) admits Periodic077e plus Returnc936 from original run 52823549790. The corresponding [Root verification](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted15/terminal01/RootVerification.json) binds all three new endpoint audits. The two immutable original [Math14 RESULT](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted14/terminal01/RESULT.json) / [Math15 RESULT](https://github.com/taco-jpg/p196-algorithm/blob/191130343d5684683e38ef449c02b689266813c5/research/checkpoints/e8-prefix-certificate-recovery/continuation197/compact_math_hosted15/terminal01/RESULT.json) files retain stage statuses, source/object identities, import context, exact resource accounting, artifact custody, plus cleanup results.

The lane registry count 36 is not a repository-wide theorem or module count. Math13's preparation time remains unmeasured; exact cumulative actual time remains null. This publication does not revise any historical charge or acceptance.

## Publication boundary

This record leaves the flat modules `CompactHeadFootprint`, `CompactPeriodicHeadFootprint`, `CompactReturnHeadPropagation` unchanged in their exact CP53 environment. Their imports include original flat modules; private-name references encode those module names. Moving the files beneath a new `P196.*` module path would require a separately reviewed integration.

The append-only publication plan uses the fresh main commit as first parent, CP53 as an additional historical parent, with only this report plus its manifest added to the main tree. The CP53 sources, complete audits, original receipts, checkpoint states remain reachable at their immutable paths. No source tree, workflow, solver control, active registry, or build configuration is imported by that history link. Full canonical source integration remains a separate obligation.
