# A 15-state collision filter and a shared five-column exclusion

**P196 is open.** Research checkpoint on [PR 509](https://github.com/taco-jpg/p196-algorithm/pull/509), continuing the [complete predecessor reader](FORWARD.md). Names below are in `Fusion196.Forward`. Six additional Lean 4.19 modules compiled and passed same-object kernel replay. All audited endpoints use only subsets of propext, Classical.choice and Quot.sound.

## The three latest learner conflicts

| Exact folded word | Full-word predecessor | Result on the earlier forward layers |
| --- | --- | --- |
| dgrA = ([3,6,17],none) | Only ([1,13,8],none) | Passes layer 1, fails layer 2 |
| cqkA = ([2,16,10],none) | Only ([1,8,5],none) | Passes layer 1, fails layer 2 |
| bscI = ([1,18,2],some 14) | None | Fails layer 1 |

`ShortCuts.lean.in` proves these statements in `dgr_iff`, `cqk_iff`, `noBsc`, `sharp_dgr`, `sharp_cqk`, and `cut_bsc`. Here the predecessor is a folded word. Distinct integers with equal pair sums are not distinguished.

**These three exclusions extend to arbitrary continuations.** With at least two pairs, a first sum of 1 forces the next sum to be at most 10. With at least three pairs, a beginning [1,1] forces the third sum to be at most 10, and the beginnings [1,8,5], [3,6,17], and [2,16,10] are impossible. The proof in `ShortGuard.lean.in` uses only complete coverage of the open inner carry boundary and the original admissibility assumptions. At the width-five predecessor boundary, a center coefficient 5 is impossible by parity. `short_actual` holds at every time on the actual 196 orbit. These arguments preserve the longer positive control [1,0,12,4] from the last packet.

[The table](micro528.dfa) is a standalone compact product coordinate. Its SHA-256 is `1e8c04d4d4c4acd1c041376d68867015e14d12a43a519f904db4fdf1fa8a8971`. The start state is 0. Each row contains an 11-bit center mask, then destinations for the pair letters 0 to 18. Absent center is bit 0. Coefficient 2j is bit j+1. The components are the preceding prefix cuts and four exact word exclusions, including the sole parent needed for bamA. `whole_seven` rejects all seven reported aliases in the two exchanges. `MicroTable.lean.in` binds all masks and transition cells. `MicroProof.lean.in` proves `micro_iff` for arbitrary valid-alphabet lengths, `micro_seed`, `micro_closed`, and `micro_not_safe`. The guard is inductive and still accepts ([1],none), a concrete safety gap. No hypothesis that the two learner implementations use this table correctly enters these proofs.

## Transfer of saved row certificates

`PrefixBarrier.lean.in` supplies `barrier_closed`. For a prefix length k, take a set B which misses the seed and every admissible word of width exactly k. Suppose that for every member of B all complete prefix predecessors are in B. The complement of the cut then contains the seed and is preserved by the true dynamics. The theorem permits cycles and does not need a rank decrease. A fold with too few exposed pairs is reconstructed using its actual center and reflected coefficients. For the case of exactly k output digits the short-width contradiction handles a potential narrower input.

`ranked_five` consumes the existing checked rank trees directly. `block164_barrier` and `block164_closed` combine **all** nodes of four trees. `CombinedCuts.lean.in` proves `certified_list` and `all164` for the distinct [164 prefixes](prefix164.json) at every time with width at least five. No age condition or waiting for a sixth pair is needed. The input trees contributed 5, 101, 23 and 35 nodes. The new result is their transfer into one all-width inductive filter. The original rank certificates and their inverse searches belong to the previous contributors.

`product_closed` and `product_live` intersect the 164-prefix filter, the 15-state language and the previous rank-gated 30-state language. The outstanding question is still exclusion of every dangerous word, or discovery of a reachable one. No claim of full safety is made.

## Provenance and reproduction

- [Researcher 531's Q certificate](https://github.com/taco-jpg/p196-algorithm/tree/5033da98f3735d425b9ab8c1d6425d5c7f7c212f/research/checkpoints/actual196-p9-q-classification/rank-cuts) provides QGrowingEighteenRankCuts and the eight-provider source and object identities, including GrandparentNongrowthFiveCuts and EarlierFiveAncestryCuts. [The O certificate](https://github.com/taco-jpg/p196-algorithm/tree/2a94c8ef3e44f6f38db87d969099887e58d4a4e2/research/checkpoints/actual196-o-eleven-verification) provides OElevenSavedRankCuts. The source and object identities for all ten imports are in [SUPPLIERS.txt](SUPPLIERS.txt). Each line names the module path, source Git blob, object Git blob, and object SHA-256. The existing provider objects were reused intact after verification, including the original Foundation object. No rank search was rerun.
- Run `sha256sum -c BARRIER.sha256`. Set `P196_LEAN_OBJECTS` to the pinned dependency root containing the sources and objects. Run `bash replay-barrier.sh` to check the dependencies, regenerate the table, and compare the two generated Lean inputs. Set `CHECKER` to the pinned checker binary and run `bash replay-barrier.sh lean` for compilation and replay from source.
- The exploratory Python controls compare the seven words and all parents and grandparents, the actual words at times 0 through 128, and the three-integer longer control. They do not establish the all-time theorems.
- The initial unsplit table compiled, but replay of its single three-letter enumeration exited 137. The replacement proves four exceptional initial letters separately and all other letters symbolically. The first failed tactic case split and diagnostics are also preserved under `attempts/`. The successful proof uses the Lean 4.19 experimental grind tactic. Its warnings are preserved. Only the final files at this directory's top level supply proof results. See [successful replay](barrier-replay.log). Full repository verification and active catalog placement remain separate from checkpoint verification.
