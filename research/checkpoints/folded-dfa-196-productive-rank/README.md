# Rank and cancellation for the folded 196 invariant

This checkpoint leaves the existence of a finite original DFA open. Its two central Lean statements use the unmodified definitions in [FinitePrefixCertificate.Core](https://github.com/taco-jpg/p196-algorithm/blob/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008/lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.lean). The initial word has pair list `[7]` and center `some 18`.

## An exact reformulation

[RankCancellation](verified/RankCancellation.lean.in) proves `Fusion196.RankCancellation.no_finite_dfa_196_iff_local_cancellation`. The original universal negation is equivalent to

```lean
∀ s : Scheme, Clash s
```

A scheme bounds the rank of a block by a natural number r. Taking a larger block containing it cannot increase rank. Each individual test word assigns one of b marks to every prefix. There is no required agreement between the markings of different test words.

Write D(0) = 0 and D(n+1) = 2D(n) + 2b + 1. To generate one rule, choose a test word A u x z of at most D(r+1) symbols, all in 0 through 18. Require x nonempty, |A| > |u|, rank(A u) = rank(u), and matching marks on A u and A u x. Drop the entire A and z from the rule. This gives **u x ↔ u in any context**, retaining the same center. These are finite tests for any fixed r and b. The resulting equations can be used repeatedly in any order.

A clash is a finite derivation from the seed, interleaving the equations with honest decimal updates, ending at an admissible bad word. Every update uses its full original admissibility premise. An equation can pass through intermediate strings without invoking any arithmetic assumption about them.

For a candidate DFA, take the image size as rank and the full state transformation as mark. The equal-rank condition makes the image of A u equal to the image of u, so x fixes every point in that image. The equation is sound at any position. The proved `no_clash_of_certificate` extracts a clash-free scheme.

For the converse, recursively split a length-D(n+1) test into a long reserve, a length-D(n) middle block and b remaining symbols. A strictly larger rank on the middle decreases the remaining rank budget. If the ranks agree, every relevant prefix and its suffix after the reserve have that same rank. Two among b+1 cuts must match, so a deletion shortens the word. Iteration bounds all representatives. The observer stores short words, and the existing terminal-mask completion theorem gives `certificate_of_no_clash` on the original DFA. This semantic construction uses classical choice. It does not exhibit a particular clash-free scheme.

## A necessary constraint on actual factors

[ProductiveRank](verified/ProductiveRank.lean.in) proves `Fusion196.ProductiveRank.uniform_avoidance`. A candidate has a family S of factors of the actual 196 folds. S is closed under taking factors and contains arbitrarily long words. For some K, each marker u of length at least K allows an edge appending y whenever u y belongs to S. The next marker is any suffix of u y. The transformation acts injectively on the image of the preceding marker. A closed walk therefore returns every such state after N! copies. The walk may combine edges seen at different clocks, and overlapping markers are allowed.

The rank choice is the largest image size attained on arbitrarily long actual intervals. All sufficiently long actual factors have rank at most that size. Taking all actual factors of at least that rank gives the required S. No assumption of periodic, recurrent or statistically random decimal digits is used.

## Evidence and remaining obligation

| Module | Source commit used by CI | Imported endpoints | Evidence |
|---|---|---:|---|
| ProductiveRank | [2c0dbcdb](https://github.com/taco-jpg/p196-algorithm/commit/2c0dbcdb6e965a6d88815315c797d1941e9665de) | 10 | [Receipt](evidence/ProductiveRank.json) |
| RankCancellation | [0d89fb57](https://github.com/taco-jpg/p196-algorithm/commit/0d89fb5746c3dab74b9568b53cbca15e2a164e1a) | 9 | [Receipt](evidence/RankCancellation.json) |

The copied sources agree with the original immutable input files byte for byte. The runner used Lean 4.19.0, lean4checker e11f65c651edd58d68ba260015d2bfde5102cd7f, and a fresh imported axiom audit. Only propext, Classical.choice and Quot.sound occur. The overall jobs failed on other modules. Reproduce the listed modules with the exact canonical imports on 2243e27c and [UniversalProfiles](https://github.com/taco-jpg/p196-algorithm/blob/7e76ef6010766254d590bbd3ccc7bc7a0b02bba9/research/checkpoints/folded-dfa-196-fusion/universal-profiles-594/drafts/03/UniversalProfiles.lean.txt), using the top-level filenames in the receipts. Original drafts remain separate.

The [46-state proof](https://github.com/taco-jpg/p196-algorithm/blob/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008/lean/P196/FoldedDFAMonitor/FortySixStateLowerBound/All.lean) and [50-state computation](https://github.com/taco-jpg/p196-algorithm/tree/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008/research/checkpoints/folded-dfa-196-fusion/congruence-search) do not establish the universal right-hand side. The exact remaining step is to force a clash for arbitrary rank bound, palette, and markings, or give an actual passing DFA. The related `ArithmeticObstruction` in ProductiveRank is only sufficient. A universal obstruction would settle the finite-certificate question alone.
