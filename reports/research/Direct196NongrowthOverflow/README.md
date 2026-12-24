# Exact mixed-source grammar before a two-step palindrome

**Status: canonical Lean compilation, official same-object kernel replay 和 all 11 endpoint axiom audits passed. P196 remains unresolved.**

Let S(n) be ordinary decimal reverse-and-add. For a positive canonical decimal word d of width L, let q(i)=d(i)+d(L−1−i). Define base(s)=s when s≤8, 和 base(s)=s−9 when 10≤s≤18. The value9 is treated by the separate neutral condition.

The new exact criterion states that S(n) grows in width 和 S²(n) is palindromic iff all three source conditions hold:

1. q(0)≥10.
2. Every adjacent pair a,b with a≠9 和 b≠9 satisfies base(a)+base(b)≤9.
3. Every interior coefficient9 has both neighbors0, or both neighbors≥9.

The original complete canonical source, symmetry, doubled odd midpoint 和 all physical carry semantics are retained. No width bound, independent port choice, all-high restriction or neutral-free restriction is imposed. The criterion describes the second output; the first output might already be palindromic. It does not assert actual196 membership or avoidance of this language.

## Mathematical proof

The existing reset identities give the target coefficient at every adjacent pair of non-nine coefficients. For a maximal nine-run, existing actual boundary formulas rule out opposite flank classes. Two low flanks must both be zero; an interior successor coefficient would then be18, so that run has length one. Two high flanks give zero on the interior 和 boundary coefficients at most9. This proves necessity 和 sufficiency for the full successor word, including both outer positions.

Maximal-run conditions reduce exactly to the local triple rule: a longer run sees an internal9 at each end, forcing both external flanks high; a singleton permits the zero-zero case. The high exterior 和 symmetry make every9-run internal.

After actual overflow, the intermediate outer pair coefficient is at most10. The existing exact palindrome criterion requires outer11 for its overflowing case. The second palindrome therefore belongs to the complete all-small case characterized above. Conversely, the high exterior condition forces the first actual overflow, closing the joint-event equivalence.

## Existing foundations 和 novelty

The proof imports existing PaperBandBudgets reset/run/boundary formulas, maximal-run existence 和 the original complete ordinary palindrome criterion. The older all-high adjacency classification 和 reset-only whole-word formulas remain prior results; this packet supplies their exact mixed low/high/neutral completion. No numerical search or graph census was run.

## Files 和 evidence

Five modules are registered in `lean/registry.d/Direct196NongrowthOverflow.json`. Their exact module/endpoint mapping 和 source/dependency hashes appear in source_manifest.json. publication_manifest.json pins the pending verification packet. The primary endpoint is `Direct196Nongrowth.canonical_overflow_second_palindrome_iff_local`.

Source checkpoint c6a5dac2adb59f1ceec62191ba5b5154dc247159 preserves the first four complete modules before compilation; later source variants 和 failed diagnostics will be retained. This source history is retained separately from the subsequent verification record.
