# Universal insertion of powers after a cubic threshold

This is a paper proof and an executable witness test. It has no Lean verification claim. It addresses the power subproblem in [the insertion criteria](README.md). The seed-to-bad construction for every finite size remains open.

## Statement

Write X^n for n copies of a fixed finite block X. Fix k ≥ 1. Let n ≥ k³ and suppose p ≥ 0 is divisible by every positive integer through k. Then

```
Smaller k (X^n) (X^(n+p)).
```

Here [Smaller](https://github.com/taco-jpg/p196-algorithm/blob/73cdb643ecf1a1d07091e999e6fee68713af1286/research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/drafts/02/UniversalDeletion.lean.txt) means that for *every* decoration of the longer word by k colors at the cuts, one can decorate the shorter word so that the outer colors agree and its sequence of triples (left color, letter, right color) embeds by deletion into the longer one. The actual subsequence can depend on the coloring. The shorter word is fixed in advance.

## Proof

The empty block case is reflexive. Otherwise, take any decoration of the longer word. Sample only the colors at block boundaries. This gives a directed path of n+p edges whose vertices have k possible colors. Each edge carries the entire painted copy of X. Removing a contiguous closed subpath preserves the endpoints and adjacency of the remaining path. Thus the painted letters retained inside complete copies constitute the required subsequence once exactly p edges have been removed.

Protect the first k³ edges. Divide them into k² disjoint windows of k consecutive edges. Each window has k+1 vertices, hence a closed nonempty subpath of length at most k. Choose one in each window. Some common length d in the range 1 through k occurs in at least k windows. Mark k such subpaths. The marked edge intervals are disjoint, though their endpoints can coincide.

Let t be the number of edges still to remove. Initially t=p, divisible by d. The unprotected suffix has at least t edges because n ≥ k³. While t ≥ kd, inspect the first kd+1 vertices of the current suffix. Label them by the pair consisting of color and current vertex index modulo d. Two vertices have the same label. Delete the closed subpath between them, having positive length at most kd and divisible by d. Decrease t by that length. This preserves divisibility, nonnegativity, the lower bound on suffix length, and the endpoint colors. The process terminates by strict decrease of t.

At termination 0 ≤ t < kd and d divides t. Erase exactly t/d of the marked subpaths in the protected prefix. The intervals share no edges, and every erased interval starts and ends at the same color. Exactly n complete copies remain, with the endpoint colors and all retained letter triples unchanged. This proves the statement for every fresh coloring of the expanded word.

For a single-letter block the divisibility condition is also necessary. Color the successive cuts cyclically modulo each d from 1 through k. Every retained edge advances one modulo d. Preserving both endpoints forces n ≡ n+p modulo d. No optimality claim is made about k³.

## Simultaneous insertions

By concatenation, the same conclusion holds for independent powers in any fixed contexts. A common choice of the increment also works. In particular, fix positive arity s, nonempty equal-width blocks X₁,…,Xₛ, and a finite-valued tag on words. Color each exponent m in the progression k³ + j·lcm(1,…,k) by the vector of tags of X₁^m,…,Xₛ^m. One vector occurs at unboundedly many exponents. Take two exponents n < m from that class. The first can exceed any fixed threshold. After choosing it, the second can exceed any prescribed function of the first.

This supplies the aligned pieces of [BalancedInsertion.Jump](drafts/01/BalancedInsertion.lean.txt) with empty remainder. Their common old and new lengths are n and m multiplied by the shared block width. Each piece is smaller in the universal painted sense and retains its own tag. The transfer does not require a common coloring of successive edited rows.

The construction does not force the real orbit to contain those powers, and it gives no arithmetic descent on its own. One sufficient next step would be to find, for each k, a real orbit row containing such a power configuration whose chosen enlargement leads by the original admissible updates to a legal BadWord. More generally several such edits could be interleaved with admissible updates.

## Executable witness check

Run `node universal-power.mjs`. The [script](universal-power.mjs) selects actual indices and verifies length, strict increase, color compatibility and both endpoints in a separate pass. The in-memory JavaScript run exhausted every 2-color boundary assignment at n=8 and p in {2,4,6}, then checked 1,200 deterministic pseudorandom or periodic examples for k from 1 to 10.

```text
{ exhaustive: 43008, other: 1200, cases: 44208 }
```

The calculations test the algorithm. The argument above covers arbitrary sizes.
