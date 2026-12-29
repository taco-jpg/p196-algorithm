# Decimal 196 · exact inverse calculations for folded DFAs

**The all-size question is open.** This checkpoint proves structural conditions on any closed, safe DFA accepting the literal 196 seed. It supplies no passing automaton and no contradiction for every finite state count. It makes no conclusion about 196 being Lychrel.

## Checked components

The 35 audited declarations compiled with Lean 4.19.0, passed independent kernel replay and passed an axiom check after fresh import. Each archived source has the same Git blob as its CI input. The individual receipts include immutable commits, source and object SHA-256 hashes, job links, commands, declarations and log excerpts. Some shared jobs also tested drafts that failed. Only the individual successes below are claimed.

| Module | What it proves | Audited declarations | Receipt |
|---|---|---:|---|
| [GrowthDecoder](verified/GrowthDecoder.lean.in) | All growing folded preimages, including runs of 9 | 5 | [162237612400](evidence/162237612400.json) |
| [GrowthInverse](verified/GrowthInverse.lean.in) | Non-neutral growth, legal three-step hits and the time 3 and 8 exclusions | 9 | [162237612400](evidence/162237612400.json) |
| [PreimageClosure](verified/PreimageClosure.lean.in) | Regular inverse closure and saturation under equal successors | 3 | [162237612400](evidence/162237612400.json) |
| [GrowthMasks](verified/GrowthMasks.lean.in) | The 72 time-16 blocks and adaptive collisions | 5 | [162240824442](evidence/162240824442.json) |
| [FlatDecoder](verified/FlatDecoder.lean.in) | Two required output nines of the same parity for a flat collision | 5 | [162240824442](evidence/162240824442.json) |
| [GrowthNines](verified/GrowthNines.lean.in) | Exact alternating preimages of a full row of nines | 3 | [162243251090](evidence/162243251090.json) |
| [InverseRoutes](verified/InverseRoutes.lean.in) | An all-size equivalence allowing both forward and backward moves | 5 | [162243251090](evidence/162243251090.json) |

## How the inverse works

Let q be a legal symmetric coefficient list of width L, c its carry into each position, and y its successor of width L+1. Define Aᵢ = qᵢ + 1 + c(L−i) − 10c(i+1). This quantity lies in 0 through 11. Reflection exchanges 0 with 11 and leaves every other value unchanged. Write f for that permutation.

The target alone gives A₀ = y₀ + 1 and Aᵢ + f(Aᵢ₋₁) = yᵢ + 2 for 0 < i < L. The free data are bits b(0) through b(L). Set qᵢ = Aᵢ + 10b(i+1) − 1 − b(L−i). The Fit checks enforce the original legality conditions, both endpoint carries, the local decimal inequalities, and the untruncated equations. The theorem folded_preimage proves exact correspondence including the original fold and center. Neither a target with an invalid subtraction nor an unpaired odd center is silently accepted.

When q contains no 9 and starts at 10 or above, put zᵢ = qᵢ − 9⌊qᵢ/10⌋. Then y has endpoints z₀ and interior coefficients zᵢ₋₁ + zᵢ. Two such rows at one width have equal full successors exactly when their reduced rows agree. A sufficient condition for a palindrome at the third ordinary step is z₀ ≤ 4 with all adjacent sums from 10 to 13. This condition works at arbitrary width and gives two explicit common-suffix tests.

* At time 3, [13,7] with no center is accepted by closure. No [13,j] followed by a nonempty word over {5,6,14,15} can reach its prefix state, for j in {7,16}.
* At time 8, [10] is accepted with suffix [6,14] and center 14. With the same suffix and center, [10,18,j] is rejected for j in {4,13}. It remains rejected if extended first by 6 or 15 and then by any word over {5,6,14,15}.

PreimageClosure takes a finite machine M to a finite machine that accepts each legal q exactly when q avoids immediate Bad and the successor belongs to M. If M is closed and safe with the seed, so is the new machine. Therefore one can require equal acceptance on every pair of immediately safe legal rows with the same next fold without changing the existence question. The construction also works for any prescribed finite number of iterations.

At time 16 the accepted prefix is [16], with common suffix [18,14,1] and center 0. Take either [8,7,7] or [8,4,6,3,7,7] and independently add 0 or 9 to every letter. This gives 72 blocks. Inserting any nonempty concatenation after [16] is impossible for a return to the same state. Each short block emits [15,15,14] at the inner cut, each long one emits [15,12,10,9,10,14], and both restore the same boundary value. The resulting time-17 word is rejected by Fusion196.Mixed.rejected7 in the checked MixedProducts module. The adaptive_masks theorem also handles a distinct nonempty product chosen at each reachable state.

When two distinct legal folded inputs of the same width have the same full successor without growth, every changed carry at j is bracketed by two output nines at positions of the same parity. Even width requires at least two nines in the independent half. In odd width [1,9,10] with center 0 and [1,14,9] with center 10 both give [3,9,0] with center 2, so one independent nine can suffice.

A legal growing row gives a full target of nines exactly when its first coefficient is 18, its even positions use 9 or 18, its odd positions use 0 or 9, and adjacent nines do not occur. The test uses zero-based indices in the full symmetric word. More generally two successive interior output nines force the reduced code to repeat after two positions.

The exact inverse route criterion starts at the seed with budget n. One backward move to a legal predecessor avoiding immediate Bad changes k to 8(46k)² + 1. A physical forward move can preserve that budget or undo the last increase. At any stage, a switch to a legal word is allowed when the two words have equal actions from every state of every transition table at the current budget and the same optional center. The existence of a finite route to Bad for every positive n is equivalent to the requested theorem. An actual proof of such routes for unbounded n is still needed.

## Reproduction

The baseline is [2243e27c](https://github.com/taco-jpg/p196-algorithm/tree/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008). The verification workflow read only the referenced import closure. Reproduce with the source names stripped of the final .in, the exact top-level peer pins in each linked CI manifest and the commands in each receipt. The original DFA, accepts, Closed and Safe definitions are unchanged. The allowed axioms are propext, Classical.choice and Quot.sound.

Run the two finite diagnostics from this folder with Node.js. Their [recorded output](diagnostics/results.json) covers all 198,909 legal full coefficient words at widths 1 through 8 and a separate BigInt replay of 5,256 products of one or two blocks. The repeated count measures rows after the first for each shared flat output. These computations are regression tests only.

```sh
node diagnostics/widths.mjs
node diagnostics/masks.mjs
```

## Continuation

The drafts for ReversibleGrowth await complete verification. Earlier unsuccessful source versions remain in drafts for provenance.

A fixed bound on the palindrome horizon cannot by itself force an unbounded family of common-suffix distinctions while the real orbit avoids those horizons. The next unresolved obligation is to derive an unbounded obstruction from actual acceptance and lawful substitutions, or to supply a concrete machine passing the original checker. The inverse equations can generate candidates for those routes without guessing a whole forward trajectory.
