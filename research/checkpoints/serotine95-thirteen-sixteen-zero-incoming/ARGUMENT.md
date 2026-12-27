# ThirteenSixteenZero incoming obstruction — source checkpoint

Status: source/API author checks pass (81 checks, zero failures). Lean parsing, native compilation, official replay and imported type/axiom acceptance are pending. P196 remains UNDECIDED.

## Exact mathematical obligation

For a positive actual clock k, a canonical representation d of orbit 196 k of width W at least four cannot have the first three folded columns [13,16,0]. The single public endpoint is actual196_thirteen_sixteen_zero_prefix_impossible, with exactly nine explicit callers in the order k, W, d, hk, hcanon, hW, h0, h1, h2. Its complete raw type is recorded literally in API_BINDINGS.json and in the imported audit. No fourth-column or extra history hypothesis is introduced.

## Correlated proof

First exclude W = 4 by reflection: folded columns 1 and 2 would be equal, contradicting 16 and 0. Therefore W is at least five, and the accepted actual-predecessor helper provides one canonical predecessor r at the SAME actual clock k-1, with width L at least four, admissibility, nextWidth = W, and the complete next-column join. Every subsequent cell uses this same r, L and carry function.

A growing predecessor has output outer column at most ten, contradicting the requested outer column thirteen. The predecessor is nongrowing.

The accepted head-thirteen scalar helper gives old outer column six and the next low/reflected carry pair (0,1). The new second-column cell NgCell x 0 1 16 a b forces x = 18, a = 1 and b = 0. The third output column therefore requires NgCell x 1 0 0 a b, which is impossible. In that final cell, the reflected carry zero forces x+b < 10. If the low outgoing carry a is zero, the output equation is 0 = 2*x+1+b. If a is one, the low carry equation and the reflected bound force x=9, while the output equation would require 10 = 19+b. Both alternatives are contradictory.

The private composition lemma needs only L at least three; the actual predecessor supplies the stronger L at least four. All three output hypotheses are transported through the full supplied column join, without inventing a separate predecessor or independently combining carry possibilities.

## Reuse and diagnostic custody

Six private declaration bodies are copied literally from already accepted sources: NgCell, ng_cell, same_canonical_columns, actual_predecessor and growing_outer_at_most_ten from the U9 source; ng_0_0_thirteen from ThirteenEighteen. Full donor sources, saved acceptance receipts, selected accepted records, exact declaration bodies and all public donor interfaces are retained in AUTHOR_INPUTS.json. The existing public donor endpoints do not express this [13,16,0] input, so their accepted local helpers are reused. The historical ThirteenEighteen transcript is partial at the cohort level; its selected module has all three successful stages. This checkpoint does not upgrade the historical cohort.

The new diagnostic was invoked exactly once and is CLOSED1_RESULT_SAVED. It checks only the two new scalar cells: 152 assignments, one antecedent and zero failures. The target-16 cell has the unique witness (18,1,0); the target-zero cell has no witness. The code, result and invocation latch are preserved. The author reproduction script reads and validates this saved evidence; it never reruns that diagnostic or any accepted proof/scalar check.

## Relevance and limits

Once natively accepted and consumed with the separate positive-clock bridge, this obstruction eliminates the [13,16,0] growing predecessor branch of FourElevenEvenThirdIncomingProfile. The source is outside the fixed FIVE native cohort currently being prepared; no selection is expanded here.

A separate preliminary blanket [3,9,2] obstruction proposal was withdrawn after R126 found the surviving correlated predecessor [1,9,11]. That failed proposal is not a premise or dependency of this proof. This checkpoint neither asserts an occurrence of [13,16,0] nor establishes the global 196 conjecture.

## Reproduction

Run `node reproduce_author.mjs` in this checkpoint directory. It reproduces all 81 static checks from the complete serialized inputs and compares them to AUTHOR_CHECKS.json. Native acceptance requires the separately controlled strict compilation, official replay and full imported type/axiom audit.
