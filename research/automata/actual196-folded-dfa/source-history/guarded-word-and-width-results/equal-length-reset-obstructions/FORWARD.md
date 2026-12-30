# A complete predecessor test for folded words on the literal 196 orbit

**P196 remains open.** This checkpoint answers the [product learner's question](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8171344752) about an edited word, and gives an exact finite test for any one complete folded word. All seven new modules compiled with Lean 4.19.0. The independent checker replayed all seven original objects. The proof depends on the [previous guarded seed](GUARD.md), the original Agent107 folded transducer, and the existing DecimalWidthGrowth potential. All new names below are in `Fusion196.Forward`.

## The collision at time three

The word called bamA by the learner consists of [1,0,12] with **no center**. Its single possible folded parent is [10,9] with center coefficient 2. The parent satisfies the old 30-state guard. It has no parent of its own. The literal seed is distinct from both. Thus this word really survives the first image and disappears in the second. `BamCheck.lean.in` proves `bam_iff`, `guard_accepts_parent`, and `bam_two`. `CollisionLayer.lean.in` proves `first_bam_kept`, `bam_cut`, and `learner_cuts`.

| Encoded word | Pairs | Center coefficient | First proved exclusion layer |
| --- | --- | --- | --- |
| bbE | 1,1 | 6 | 1 |
| baqJ | 1,0,16 | 16 | 1 |
| bbmA | 1,1,12 | absent | 1 |
| bamA | 1,0,12 | absent | 2 |

All four exclusions hold at every time on the real 196 orbit. The decimal example 109300 produces 113201 and then the palindrome 215512. It witnesses termination of that alias. It is not asserted to be an iterate of 196.

Rejecting **every** word starting [1,0,12] on this evidence would be invalid. The chain 5490200 → 5511145 → 10922300 gives folded words ([5,4,11],0), ([10,9,2],2), ([1,0,12,4],absent). The input passes the base gate, so the longer output survives layer two. See `prefix_survives`, `numeric_survivor` and `numeric_alias`. This refutes a uniform two-step image exclusion of that prefix. Actual reachability of the longer output is a separate question.

## Exactness on an arbitrary complete word

1. `ForwardPath.lean.in` proves `link_iff` and `real_step`. The recursive walk is equivalent to a true admissible update. Every successful walk is realizable by a positive integer and its successor, including the symmetry of unread coefficients.
2. `BackReader.lean.in` proves `image_iff`. For any Boolean predicate P on whole words, the executable inverse reader accepts v exactly when there is a physical edge u → v with P(u). The search tries both initial overflow bits, pair letters 0 through 18, both next high carries, and the absent center plus the ten even values. A last pair can be produced by the terminal extra. The reader handles this separately from a regular edge.
3. `FoldedRank.lean.in` proves agreement of admissible columns from equal folded words and `rank_lt`. With W the full width and a the outer coefficient, put r = 4W − lowerPotential(a). The published potential is 4 at 1, 3 at 2, 2 at 3 through 5, 1 at 6 through 10, and 0 elsewhere. Rank increases strictly on every real folded update. Its initial value is 11. `at_step` proves that edges sharing the same middle word compose on the actual orbit. This prevents splicing different integers into an invalid trajectory.
4. `ForwardTower.lean.in` starts with the 30-state guard restricted to the seed or rank above 11. Replace a language P by {seed} ∪ image(P). Every layer is a seed-containing closed language contained in the previous layer. `layer_exact` shows that at depth k, every word of rank at most k+11 passes exactly when it occurs by time k. Thus `reaches_iff` decides literal occurrence of w using k = max(0,r(w)−11). `actual_bound` bounds its time. The recursive algorithm may be exponentially expensive. The result has no common finite stopping depth for unbounded widths.
5. `ForwardSafety.lean.in` proves `exact_counterexample` in both directions. A palindrome occurs iff a dangerous folded word passes its own exact depth. The equivalent `decimal196_iff_cuts` allows **different** rejection depths for different dangerous words. `family_suffices` also permits separately proved closed seed monitors. No cover of all dangerous words is claimed.

## Reproduction and remaining gap

Run `sha256sum -c FORWARD.sha256` and `bash replay-forward.sh`. The probe retains the discovery calculations for the four sample words, two controls, six open prefixes and 2 × 11 × 19 complete-word tests up to three layers. The latter grid is diagnostic only. The stated conclusions use Lean proofs. Set `P196_LEAN_OBJECTS` to the compiled original dependency root and `CHECKER` to the pinned Lean4Checker binary, then run `bash replay-forward.sh lean` to reproduce compilation and object replay from source. [Original replay output](forward-replay.log) and per-module axiom logs are included. Only subsets of propext, Classical.choice and Quot.sound occur.

The unresolved mathematical obligation is a uniform argument covering both kinds of dangerous words at arbitrary width, or a concrete reachable dangerous word. The current learner observations specify no valid replacement for this obligation. This packet lives outside the active build. The full project gate and canonical catalog integration are separate.
