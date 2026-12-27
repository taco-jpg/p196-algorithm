# ThirteenSixteenZero incoming obstruction — source checkpoint

Status: source/API author checks pass (94 checks, zero failures). Lean parsing, native compilation, official replay and imported type/axiom acceptance are pending. P196 remains UNDECIDED.

## Exact mathematical obligation

For a positive actual clock k, a canonical representation d of orbit 196 k of width W at least four cannot have the first three folded columns [13,16,0]. The single public endpoint is actual196_thirteen_sixteen_zero_prefix_impossible, with exactly nine explicit callers in the order k, W, d, hk, hcanon, hW, h0, h1, h2. Its complete raw type is recorded literally in API_BINDINGS.json and in the imported audit. No fourth-column or extra history hypothesis is introduced.

## Correlated proof

First exclude W = 4 by reflection: folded columns 1 and 2 would be equal, contradicting 16 and 0. Therefore W is at least five, and the accepted actual-predecessor helper provides one canonical predecessor r at the SAME actual clock k-1, with width L at least four, admissibility, nextWidth = W, and the complete next-column join. Every subsequent cell uses this same r, L and carry function.

A growing predecessor has output outer column at most ten, contradicting the requested outer column thirteen. The predecessor is nongrowing.

The accepted head-thirteen scalar helper gives old outer column six and the next low/reflected carry pair (0,1). The new second-column cell NgCell x 0 1 16 a b forces x = 18, a = 1 and b = 0. The third output column therefore requires NgCell x 1 0 0 a b, which is impossible. In that final cell, the reflected carry zero forces x+b < 10. If the low outgoing carry a is zero, the output equation is 0 = 2*x+1+b. If a is one, the low carry equation and the reflected bound force x=9, while the output equation would require 10 = 19+b. Both alternatives are contradictory.

The private composition lemma needs only L at least three; the actual predecessor supplies the stronger L at least four. All three output hypotheses are transported through the full supplied column join, without inventing a separate predecessor or independently combining carry possibilities.

## Reuse and diagnostic custody

Seven private declaration bodies are copied literally from already accepted sources. Five representation/carry helpers come from U9; ng_0_0_thirteen comes from ThirteenEighteen; ng_1_0_zero_impossible is also already accepted in ThirteenSevenOneZeroObstruction. The last reuse was discovered after the first author checkpoint. Full donor sources, saved acceptance receipts, selected accepted records, exact declaration bodies and all public donor interfaces are retained in AUTHOR_INPUTS.json. Their public endpoints do not directly express this [13,16,0] input. The Thirteen historical transcript remains partial at the cohort level; each selected donor module has all three successful stages.

Only ng_0_1_sixteen is a new scalar implication. The original diagnostic was invoked once before the seventh accepted helper was identified. Its 152 assignments comprise 76 genuinely new target-16 assignments and 76 target-zero assignments that, retrospectively, duplicate an accepted scalar lemma. There was one total antecedent and no failure. This unnecessary accepted scalar check is explicitly recorded; the prior claim that both scalar cells were new is superseded. No diagnostic was rerun after discovery. The original code, result and CLOSED1_RESULT_SAVED invocation latch remain unchanged.

PROVENANCE_CORRECTION.json preserves the correction, the unchanged source/audit identities and the prior author-final reference. The corrected author reproduction validates all 94 static checks from complete returned inputs. It does not execute either scalar diagnostic or replay any accepted proof.

## Relevance and limits

Once natively accepted and consumed with the separate positive-clock bridge, this obstruction eliminates the [13,16,0] growing predecessor branch of FourElevenEvenThirdIncomingProfile. The source is outside the fixed FIVE native cohort currently being prepared; no selection is expanded here.

A separate preliminary blanket [3,9,2] obstruction proposal was withdrawn after R126 found the surviving correlated predecessor [1,9,11]. That failed proposal is not a premise or dependency of this proof. This checkpoint neither asserts an occurrence of [13,16,0] nor establishes the global 196 conjecture.

## Reproduction

Run `node reproduce_author.mjs` in this checkpoint directory. It reproduces all 94 static checks from the complete serialized inputs and compares them to AUTHOR_CHECKS.json. Native acceptance requires the separately controlled strict compilation, official replay and full imported type/axiom audit.
