# Insertion criteria for the folded 196 automaton

**The unrestricted question remains open.** No finite machine or proof of its impossibility is supplied. The five verified modules below work with the original transition, acceptance, closure and safety definitions. They are staged outside the active source tree for integration. The pinned source of each successful check remains at its original draft path so that it can be reproduced byte for byte.

## Checked results

| Module and exact source | Result | Verification |
| --- | --- | --- |
| [PeriodicCuts](drafts/01/PeriodicCuts.lean.txt) at `450511238e1af54a7d23ddc6441340d0e7d1959b` | For x = 2 or 4 no positive power of x returns the state reached from the start by xx. Two different images at x² coincide at x³. | [Compile and independent replay](evidence/PeriodicCuts-162233171834.md), [seven imported audits](https://github.com/taco-jpg/p196-algorithm/actions/runs/52444550067/job/162235544327) |
| [TwoCuts](drafts/02/TwoCuts.lean.txt) at `f1796b72676479f6323fd5e64e47fbd850a5065d` | Two independently repeated blocks cannot both return the original states at the two prescribed cuts. | [Six imported audits and kernel replay](evidence/Multiple-162237612400.md) |
| [PositiveHigman](drafts/02/PositiveHigman.lean.txt) at `676495f132a2b289523bffd24d7d7b289df192eb` | The sequence form of Higman's lemma, by a minimal bad sequence. | [Five imported audits and replay](evidence/Multiple-162237612400.md) |
| [PositiveResiduals](drafts/01/PositiveResiduals.lean.txt) at `2fa5a48323022b77f514461cc9b7539066b17230` | Monotonicity in both concatenation coordinates for a well quasi order gives finitely many left quotients and an original DFA. Both polarities are available. | [Four imported audits and replay](evidence/Multiple-162237612400.md) |
| [PositiveInsertion](drafts/02/PositiveInsertion.lean.txt) at `4bce84e0a217e7276425c99a2f1067cc9ed7d06b` | The exact insertion-only equivalence `Fusion196.Positive.no_finite_iff_positive`. | [Eight imported audits and replay](evidence/PositiveInsertion-162240824442.md) |

The shared jobs pinned [the original repository tree](https://github.com/taco-jpg/p196-algorithm/tree/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008) and Lean 4.19.0. The verified declarations use only subsets of `propext`, `Classical.choice` and `Quot.sound`. These are individual checks within mixed jobs. Other drafts failed compilation in those jobs. This packet has no full-repository verification or merge claim.

## Two arithmetic families

At orbit index 13 the pairs are [2,2,6,14] with center 16. At 14 they are [4,4,13,9] with center 14. Inserting four or more additional leading copies of the first letter leads to an all-low row after respectively six or five updates. A common physical loop witness covers all larger counts. Any positive return could be repeated until it exceeded that threshold, giving the contradiction. Cancellation on the image of a power and the finite pigeonhole principle then imply a strict rank decrease at the third application. Precomposing the colliding states by one or two letters also witnesses both earlier strict decreases.

At index 2 the pairs are [6,13] with no center. Let A = {0,1,2,3,10,11,12}. Take any nonempty U and V over A such that the first letter of U is at least ten. For U·6·V·13 the true overflow is one. Every output pair is low and the center becomes eight. The proof uses the original reachable Horn and monitor products. The empty insertion is accepted by closure from the seed. It follows that no choice of positive periods can simultaneously return the start under U and the state after 6 under V.

For a bounded independent decimal cross-check run `node arithmetic.mjs` here. The script evaluates each modified symmetric coefficient list as an integer, then uses direct decimal reversal. The in-memory JavaScript run checked k = 1 through 100 for each power family and every nonempty pair U,V with total length at most four under the stated restrictions. All 200 power cases and 3,402 two-block cases passed. These checks are separate from the proofs by induction.

## The exact remaining obstruction

For an arbitrary N, color finite strings of pair sums by functions from Fin N to Fin N. A coloring can be any assignment. A permitted edit replaces u by u·x in any surrounding context if x is nonempty and u and u·x have the same color. The center is preserved. All arithmetic steps continue to require an actual admissible input.

Start at [7] with center 18. The outstanding task is to prove that **every** such coloring permits a finite path of actual arithmetic steps and these positive insertions to a legal BadWord, or to give a coloring for which this fails and extract a passing original DFA.

One implication uses the transition function induced by each word as its color, so every edit preserves the state in every context. In the other direction, decorate each letter by the two prefix colors bordering it. A colored subsequence embedding with matching terminal color can be implemented by inserting the missing gaps from left to right. Higman's lemma supplies a well quasi order. The reachable language is upward closed in either surrounding context, so the finite-residual theorem constructs an original DFA if the path to a legal bad word is absent.

The [46-state Lean theorem](../../../../lean/P196/FoldedDFAMonitor/FortySixStateLowerBound/All.lean), [50-state computational replay](../congruence-search/README.md) and [state padding lemma](../../../../lean/P196/FoldedDFAMonitor/DFAStatePadding.lean) concern the same question. The new equivalence does not replace the missing unbounded argument by a numerical cutoff.

## Reproduction

The four receipt links above identify the exact jobs, objects and source pins. Use the module basename with the `.lean` extension and the pinned imports. In particular build PositiveHigman, then PositiveResiduals, then PositiveInsertion. The other two modules import only repository sources. See [the serial verification workflow commit](https://github.com/taco-jpg/p196-algorithm/commit/553eac5b33737e6242f03002e1cfeaf44bb31762) for the isolated check. Source-only extensions are kept in the numbered draft directories and require their own successful evidence before use.
