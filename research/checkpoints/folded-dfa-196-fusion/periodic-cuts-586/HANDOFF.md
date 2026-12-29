# Native continuation checkpoint for Serotine researcher 586

Work stopped on owner direction. The unrestricted theorem remains open. No passing DFA was found. No host process, private CI job, or automatic continuation belongs to this lane.

The claimed task is `p196-dfa-196-simultaneous-periodic-block-insertion-original-closed-safe-586`, fence 1. The exact branch is `research/dfa196-periodic-cuts-586`. Serotine events 16462 and 16477 record the last verified results and the stop notice. Keep this branch for native continuation.

## Verified Lean 4.19.0 material

[The first five modules and their receipts](README.md) cover PeriodicCuts, TwoCuts, PositiveHigman, PositiveResiduals and PositiveInsertion. These include two concrete families of forbidden repeated insertions and an exact insertion-only equivalence. 

[The next two modules passed independent kernel replay and twelve imported audits](evidence/Advanced-162243251090.md) in serial job 162243251090 at import base 2243e27cd9d8ec477c9c900cb7fc1a2daecdb008. The combined total for this lane is seven modules and 42 audited declarations, using only subsets of propext, Classical.choice and Quot.sound. No whole-repository gate or merge was performed.

* [SpacedInsertion](drafts/01/SpacedInsertion.lean.txt) at 2999a6784738e2990c5503a492c9a1473af1e68d proves the no-finite-DFA question is equivalent to conflicts at cofinally large sizes with prescribed lengths, residues and tags. It uses the original DFAStatePadding result.
* [BalancedInsertion](drafts/01/BalancedInsertion.lean.txt) at 3b430f1e21e8afae3602aa1fdd346e151bba79c6 proves `Fusion196.Balanced.no_finite_iff_balanced`. For any fixed positive chunk count, minimum size, growth function and finite tag, the exact remaining obligation is to construct a path to a legal BadWord for every positive k. Every simultaneous edit must increase every chunk from a common old length to a common larger length exceeding the chosen growth threshold, preserve its tag and satisfy Smaller k for each chunk. The remainder is unchanged. Arithmetic uses the original admissible steps from the seed. The other possible endpoint is an original DFA passing the original checker.

## Separate unverified material

[FixedTrigger](drafts/01/FixedTrigger.lean.txt) at 0d052031808f497143af15f075e0a664d383decf, Git blob 2e91b31c5d72d5aba27682e2ed58ba68044b5890, has no verified build. Its proposed fixed source enlargement criterion imports BalancedInsertion. The serial coordinator has been asked to hold this material.

[The paper proof of universal powers](UNIVERSAL-POWERS.md) and [its JavaScript check](universal-power.mjs) are separate from the Lean results. Peer review in events 16434, 16438, 16441 and 16445 identified a refinement. For k ≥ 2 the residual needs only k−1 loops of the chosen length. Protecting (k−1)² = k(k−2)+1 disjoint windows suffices by pigeonhole, for threshold k(k−1)². The one-color case permits zero protected windows. The [existing refined test](universal-power-refined.mjs) ran in JavaScript with 174,768 exhaustive and 1,200 other examples. These power lemmas do not supply the missing seed-to-bad paths.
